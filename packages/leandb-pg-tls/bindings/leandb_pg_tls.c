#if defined(__i386__) || defined(_M_IX86) || defined(__arm__) || \
    (defined(__SIZEOF_POINTER__) && __SIZEOF_POINTER__ == 4)
#error "32-bit platforms are not supported by leandb_pg_tls."
#endif

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <lean/lean.h>
#include <arpa/inet.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define LEANDB_TLS_API __declspec(dllexport)
#else
#define LEANDB_TLS_API __attribute__((visibility("default")))
#endif

/* Opaque OpenSSL / LibreSSL types */
typedef struct ssl_ctx_st SSL_CTX;
typedef struct ssl_st SSL;
typedef struct ssl_method_st SSL_METHOD;
typedef struct bio_st BIO;
typedef struct bio_method_st BIO_METHOD;
typedef struct x509_st X509;
typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

typedef int (*pem_password_cb)(char *buf, int size, int rwflag, void *userdata);
typedef int (*ssl_verify_cb)(int preverify_ok, void *x509_ctx);

/* Stable ABI constants shared across OpenSSL 1.1+, OpenSSL 3.x, and LibreSSL */
enum {
  LEANDB_SSL_VERIFY_NONE = 0x00,
  LEANDB_SSL_VERIFY_PEER = 0x01,

  LEANDB_SSL_ERROR_NONE = 0,
  LEANDB_SSL_ERROR_SSL = 1,
  LEANDB_SSL_ERROR_WANT_READ = 2,
  LEANDB_SSL_ERROR_WANT_WRITE = 3,
  LEANDB_SSL_ERROR_SYSCALL = 5,
  LEANDB_SSL_ERROR_ZERO_RETURN = 6,

  LEANDB_SSL_FILETYPE_PEM = 1,

  LEANDB_SSL_CTRL_MODE = 33,
  LEANDB_SSL_MODE_ENABLE_PARTIAL_WRITE = 0x01,
  LEANDB_SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER = 0x02,
  LEANDB_SSL_MODE_AUTO_RETRY = 0x04,

  LEANDB_SSL_CTRL_SET_TLSEXT_HOSTNAME = 55,
  LEANDB_TLSEXT_NAMETYPE_host_name = 0,

  LEANDB_SSL_CTRL_SET_MIN_PROTO_VERSION = 123,
  LEANDB_TLS1_2_VERSION = 0x0303,

  LEANDB_BIO_C_SET_BUF_MEM_EOF_RETURN = 130,
  LEANDB_X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS = 0x4,
  LEANDB_X509_V_OK = 0
};

/* Dynamic OpenSSL/LibreSSL API table */
static struct {
  int (*OPENSSL_init_ssl)(uint64_t opts, const void *settings);
  const SSL_METHOD *(*TLS_client_method)(void);
  SSL_CTX *(*SSL_CTX_new)(const SSL_METHOD *meth);
  void (*SSL_CTX_free)(SSL_CTX *ctx);
  void (*SSL_CTX_set_verify)(SSL_CTX *ctx, int mode, ssl_verify_cb callback);
  int (*SSL_CTX_set_default_verify_paths)(SSL_CTX *ctx);
  int (*SSL_CTX_load_verify_locations)(SSL_CTX *ctx, const char *ca_file, const char *ca_path);
  int (*SSL_CTX_use_certificate_chain_file)(SSL_CTX *ctx, const char *file);
  int (*SSL_CTX_use_PrivateKey_file)(SSL_CTX *ctx, const char *file, int type);
  int (*SSL_CTX_check_private_key)(const SSL_CTX *ctx);
  void (*SSL_CTX_set_default_passwd_cb)(SSL_CTX *ctx, pem_password_cb cb);
  void (*SSL_CTX_set_default_passwd_cb_userdata)(SSL_CTX *ctx, void *u);
  long (*SSL_CTX_ctrl)(SSL_CTX *ctx, int cmd, long larg, void *parg);

  SSL *(*SSL_new)(SSL_CTX *ctx);
  void (*SSL_free)(SSL *ssl);
  void (*SSL_set_bio)(SSL *ssl, BIO *rbio, BIO *wbio);
  void (*SSL_set_connect_state)(SSL *ssl);
  int (*SSL_do_handshake)(SSL *ssl);
  int (*SSL_read)(SSL *ssl, void *buf, int num);
  int (*SSL_peek)(SSL *ssl, void *buf, int num);
  int (*SSL_write)(SSL *ssl, const void *buf, int num);
  int (*SSL_shutdown)(SSL *ssl);
  int (*SSL_get_error)(const SSL *ssl, int ret);
  int (*SSL_pending)(const SSL *ssl);
  long (*SSL_ctrl)(SSL *ssl, int cmd, long larg, void *parg);
  X509_VERIFY_PARAM *(*SSL_get0_param)(SSL *ssl);
  int (*SSL_set1_host)(SSL *ssl, const char *hostname);
  long (*SSL_get_verify_result)(const SSL *ssl);
  X509 *(*SSL_get_peer_cert)(const SSL *ssl);

  BIO *(*BIO_new)(const BIO_METHOD *type);
  const BIO_METHOD *(*BIO_s_mem)(void);
  int (*BIO_read)(BIO *b, void *data, int dlen);
  int (*BIO_write)(BIO *b, const void *data, int dlen);
  long (*BIO_ctrl)(BIO *bp, int cmd, long larg, void *parg);
  size_t (*BIO_ctrl_pending)(BIO *b);
  void (*BIO_free)(BIO *b);

  int (*X509_VERIFY_PARAM_set1_host)(X509_VERIFY_PARAM *param, const char *name, size_t namelen);
  int (*X509_VERIFY_PARAM_set1_ip_asc)(X509_VERIFY_PARAM *param, const char *ipasc);
  void (*X509_VERIFY_PARAM_set_hostflags)(X509_VERIFY_PARAM *param, unsigned int flags);
  void (*X509_free)(X509 *a);
  const char *(*X509_verify_cert_error_string)(long n);

  unsigned long (*ERR_get_error)(void);
  void (*ERR_error_string_n)(unsigned long e, char *buf, size_t len);
  void (*ERR_clear_error)(void);
} api;

static pthread_once_t g_load_once = PTHREAD_ONCE_INIT;
static pthread_once_t g_class_once = PTHREAD_ONCE_INIT;
static void *g_ssl_lib = NULL;
static void *g_crypto_lib = NULL;
static int g_load_ok = 0;
static char g_load_err[1024];
static lean_external_class *g_tls_class = NULL;

typedef struct {
  SSL_CTX *ctx;
  SSL *ssl;
  BIO *rbio;
  BIO *wbio;
  char *key_pass;
  uint8_t verify_mode;
  uint8_t closed;
  /* Set after SSL_ERROR_SSL / SSL_ERROR_SYSCALL: OpenSSL forbids further I/O
     (including SSL_shutdown) on a session that hit a fatal error. */
  uint8_t fatal;
} leandb_tls_handle;

static void *lookup_sym(void *primary, void *secondary, const char *name) {
  void *sym = primary ? dlsym(primary, name) : NULL;
  if (!sym && secondary) {
    sym = dlsym(secondary, name);
  }
  if (!sym) {
    const char *err = dlerror();
    snprintf(g_load_err, sizeof(g_load_err), "missing TLS symbol %s: %s", name, err ? err : "not found");
  }
  return sym;
}

#define LOAD_SSL(field, name) do { \
  *(void **)(&api.field) = lookup_sym(g_ssl_lib, g_crypto_lib, name); \
  if (!api.field) return; \
} while (0)

#define LOAD_CRYPTO(field, name) do { \
  *(void **)(&api.field) = lookup_sym(g_crypto_lib, g_ssl_lib, name); \
  if (!api.field) return; \
} while (0)

static void load_ssl_library(void) {
  const char *forced_ssl = getenv("LEANDB_SSL_LIB");
  const char *forced_crypto = getenv("LEANDB_CRYPTO_LIB");

  typedef struct { const char *crypto; const char *ssl; } lib_pair;
  const lib_pair candidates[] = {
    { forced_crypto, forced_ssl },
#ifdef __APPLE__
    { "/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib", "/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib" },
    { "/usr/local/opt/openssl@3/lib/libcrypto.3.dylib", "/usr/local/opt/openssl@3/lib/libssl.3.dylib" },
    { "libcrypto.3.dylib", "libssl.3.dylib" },
    { "/opt/homebrew/opt/openssl@1.1/lib/libcrypto.1.1.dylib", "/opt/homebrew/opt/openssl@1.1/lib/libssl.1.1.dylib" },
    { "/usr/local/opt/openssl@1.1/lib/libcrypto.1.1.dylib", "/usr/local/opt/openssl@1.1/lib/libssl.1.1.dylib" },
    { "/usr/lib/libcrypto.46.dylib", "/usr/lib/libssl.48.dylib" },
#else
    { "libcrypto.so.3", "libssl.so.3" },
    { "libcrypto.so.1.1", "libssl.so.1.1" },
    { "libcrypto.so", "libssl.so" },
#endif
    { NULL, NULL }
  };

  g_load_err[0] = '\0';
  size_t count = sizeof(candidates) / sizeof(candidates[0]);
  for (size_t i = 0; i < count; ++i) {
    const char *cpath = candidates[i].crypto;
    const char *spath = candidates[i].ssl;
    if (i == 0 && (!spath || spath[0] == '\0')) {
      continue;
    }
    if (!spath) {
      break;
    }
    void *clib = NULL;
    if (cpath && cpath[0] != '\0') {
      clib = dlopen(cpath, RTLD_NOW | RTLD_LOCAL);
    }
    void *slib = dlopen(spath, RTLD_NOW | RTLD_LOCAL);
    if (slib != NULL) {
      g_ssl_lib = slib;
      g_crypto_lib = clib ? clib : slib;
      break;
    }
    if (clib != NULL) {
      dlclose(clib);
    }
    const char *err = dlerror();
    snprintf(g_load_err, sizeof(g_load_err), "failed loading %s: %s", spath, err ? err : "not found");
    if (i == 0) {
      break;
    }
  }

  if (g_ssl_lib == NULL) {
    if (g_load_err[0] == '\0') {
      snprintf(g_load_err, sizeof(g_load_err), "no OpenSSL/LibreSSL shared library found");
    }
    return;
  }

  LOAD_SSL(OPENSSL_init_ssl, "OPENSSL_init_ssl");
  LOAD_SSL(TLS_client_method, "TLS_client_method");
  LOAD_SSL(SSL_CTX_new, "SSL_CTX_new");
  LOAD_SSL(SSL_CTX_free, "SSL_CTX_free");
  LOAD_SSL(SSL_CTX_set_verify, "SSL_CTX_set_verify");
  LOAD_SSL(SSL_CTX_set_default_verify_paths, "SSL_CTX_set_default_verify_paths");
  LOAD_SSL(SSL_CTX_load_verify_locations, "SSL_CTX_load_verify_locations");
  LOAD_SSL(SSL_CTX_use_certificate_chain_file, "SSL_CTX_use_certificate_chain_file");
  LOAD_SSL(SSL_CTX_use_PrivateKey_file, "SSL_CTX_use_PrivateKey_file");
  LOAD_SSL(SSL_CTX_check_private_key, "SSL_CTX_check_private_key");
  LOAD_SSL(SSL_CTX_set_default_passwd_cb, "SSL_CTX_set_default_passwd_cb");
  LOAD_SSL(SSL_CTX_set_default_passwd_cb_userdata, "SSL_CTX_set_default_passwd_cb_userdata");
  LOAD_SSL(SSL_CTX_ctrl, "SSL_CTX_ctrl");

  LOAD_SSL(SSL_new, "SSL_new");
  LOAD_SSL(SSL_free, "SSL_free");
  LOAD_SSL(SSL_set_bio, "SSL_set_bio");
  LOAD_SSL(SSL_set_connect_state, "SSL_set_connect_state");
  LOAD_SSL(SSL_do_handshake, "SSL_do_handshake");
  LOAD_SSL(SSL_read, "SSL_read");
  LOAD_SSL(SSL_peek, "SSL_peek");
  LOAD_SSL(SSL_write, "SSL_write");
  LOAD_SSL(SSL_shutdown, "SSL_shutdown");
  LOAD_SSL(SSL_get_error, "SSL_get_error");
  LOAD_SSL(SSL_pending, "SSL_pending");
  LOAD_SSL(SSL_ctrl, "SSL_ctrl");
  LOAD_SSL(SSL_get0_param, "SSL_get0_param");
  LOAD_SSL(SSL_set1_host, "SSL_set1_host");
  LOAD_SSL(SSL_get_verify_result, "SSL_get_verify_result");

  *(void **)(&api.SSL_get_peer_cert) = dlsym(g_ssl_lib, "SSL_get1_peer_certificate");
  if (!api.SSL_get_peer_cert) {
    *(void **)(&api.SSL_get_peer_cert) = dlsym(g_ssl_lib, "SSL_get_peer_certificate");
  }
  if (!api.SSL_get_peer_cert) {
    snprintf(g_load_err, sizeof(g_load_err), "missing TLS symbol SSL_get1_peer_certificate / SSL_get_peer_certificate");
    return;
  }

  LOAD_CRYPTO(BIO_new, "BIO_new");
  LOAD_CRYPTO(BIO_s_mem, "BIO_s_mem");
  LOAD_CRYPTO(BIO_read, "BIO_read");
  LOAD_CRYPTO(BIO_write, "BIO_write");
  LOAD_CRYPTO(BIO_ctrl, "BIO_ctrl");
  LOAD_CRYPTO(BIO_ctrl_pending, "BIO_ctrl_pending");
  LOAD_CRYPTO(BIO_free, "BIO_free");

  LOAD_CRYPTO(X509_VERIFY_PARAM_set1_host, "X509_VERIFY_PARAM_set1_host");
  LOAD_CRYPTO(X509_VERIFY_PARAM_set1_ip_asc, "X509_VERIFY_PARAM_set1_ip_asc");
  LOAD_CRYPTO(X509_VERIFY_PARAM_set_hostflags, "X509_VERIFY_PARAM_set_hostflags");
  LOAD_CRYPTO(X509_free, "X509_free");
  LOAD_CRYPTO(X509_verify_cert_error_string, "X509_verify_cert_error_string");

  LOAD_CRYPTO(ERR_get_error, "ERR_get_error");
  LOAD_CRYPTO(ERR_error_string_n, "ERR_error_string_n");
  LOAD_CRYPTO(ERR_clear_error, "ERR_clear_error");

  api.OPENSSL_init_ssl(0, NULL);
  g_load_ok = 1;
}

static void tls_finalize(void *ptr) {
  leandb_tls_handle *h = (leandb_tls_handle *)ptr;
  if (!h) return;
  if (h->ssl) {
    api.SSL_free(h->ssl); /* also frees rbio & wbio */
    h->ssl = NULL;
    h->rbio = NULL;
    h->wbio = NULL;
  }
  if (h->ctx) {
    api.SSL_CTX_free(h->ctx);
    h->ctx = NULL;
  }
  if (h->key_pass) {
    volatile char *p = h->key_pass;
    while (*p) { *p++ = 0; }
    free(h->key_pass);
    h->key_pass = NULL;
  }
  free(h);
}

static void tls_foreach(void *ptr, b_lean_obj_arg fn) {
  (void)ptr;
  (void)fn;
}

static void init_tls_class(void) {
  g_tls_class = lean_register_external_class(tls_finalize, tls_foreach);
}

static int ensure_ready(void) {
  pthread_once(&g_load_once, load_ssl_library);
  pthread_once(&g_class_once, init_tls_class);
  return g_load_ok;
}

static lean_obj_res io_err_str(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg ? msg : "TLS error")));
}

static void format_openssl_err(char *buf, size_t cap, const char *prefix, const SSL *ssl) {
  unsigned long err = api.ERR_get_error();
  char ossl[256] = {0};
  if (err != 0) {
    api.ERR_error_string_n(err, ossl, sizeof(ossl));
  }
  long vr = ssl ? api.SSL_get_verify_result(ssl) : LEANDB_X509_V_OK;
  if (vr != LEANDB_X509_V_OK) {
    const char *vstr = api.X509_verify_cert_error_string(vr);
    if (ossl[0] != '\0') {
      snprintf(buf, cap, "%s: certificate verify failed (%s): %s", prefix, vstr ? vstr : "unknown", ossl);
    } else {
      snprintf(buf, cap, "%s: certificate verify failed (%s)", prefix, vstr ? vstr : "unknown");
    }
  } else if (ossl[0] != '\0') {
    snprintf(buf, cap, "%s: %s", prefix, ossl);
  } else {
    snprintf(buf, cap, "%s", prefix);
  }
  /* Drain the rest of this thread's error queue so stale entries can never be
     attributed to a later, unrelated OpenSSL call on the same worker thread. */
  api.ERR_clear_error();
}

/* Record a fatal session error and format it. */
static lean_obj_res fatal_err(leandb_tls_handle *h, const char *prefix) {
  char msg[512];
  h->fatal = 1;
  format_openssl_err(msg, sizeof(msg), prefix, h->ssl);
  return io_err_str(msg);
}

static int leandb_passwd_cb(char *buf, int size, int rwflag, void *userdata) {
  (void)rwflag;
  const char *pass = (const char *)userdata;
  if (!pass || size <= 0) return 0;
  size_t len = strlen(pass);
  if (len > (size_t)size) len = (size_t)size;
  memcpy(buf, pass, len);
  return (int)len;
}

static int check_opt_cstr(b_lean_obj_arg opt, const char **out, const char *label, char *errbuf, size_t errcap) {
  if (lean_is_scalar(opt)) {
    *out = NULL;
    return 1;
  }
  b_lean_obj_arg s = lean_ctor_get(opt, 0);
  const char *cstr = lean_string_cstr(s);
  size_t byte_len = lean_string_size(s);
  if (byte_len == 0 || strlen(cstr) != byte_len - 1) {
    snprintf(errbuf, errcap, "%s contains a NUL byte", label);
    return 0;
  }
  *out = cstr;
  return 1;
}

static int is_ip_literal(const char *host) {
  struct in_addr v4;
  struct in6_addr v6;
  return inet_pton(AF_INET, host, &v4) == 1 || inet_pton(AF_INET6, host, &v6) == 1;
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_new(
    b_lean_obj_arg host_obj,
    uint8_t verify_mode,
    b_lean_obj_arg root_cert_opt,
    b_lean_obj_arg client_cert_opt,
    b_lean_obj_arg client_key_opt,
    b_lean_obj_arg key_pass_opt,
    lean_obj_arg w) {
  (void)w;
  if (!ensure_ready()) {
    return io_err_str(g_load_err);
  }

  char errbuf[512];
  const char *host = lean_string_cstr(host_obj);
  size_t host_sz = lean_string_size(host_obj);
  if (host_sz == 0 || strlen(host) != host_sz - 1) {
    return io_err_str("TLS host contains a NUL byte");
  }

  const char *root_cert = NULL;
  const char *client_cert = NULL;
  const char *client_key = NULL;
  const char *key_pass = NULL;
  if (!check_opt_cstr(root_cert_opt, &root_cert, "sslrootcert", errbuf, sizeof(errbuf))) return io_err_str(errbuf);
  if (!check_opt_cstr(client_cert_opt, &client_cert, "sslcert", errbuf, sizeof(errbuf))) return io_err_str(errbuf);
  if (!check_opt_cstr(client_key_opt, &client_key, "sslkey", errbuf, sizeof(errbuf))) return io_err_str(errbuf);
  if (!check_opt_cstr(key_pass_opt, &key_pass, "sslpassword", errbuf, sizeof(errbuf))) return io_err_str(errbuf);

  leandb_tls_handle *h = (leandb_tls_handle *)calloc(1, sizeof(leandb_tls_handle));
  if (!h) {
    return io_err_str("out of memory allocating TLS handle");
  }
  h->verify_mode = verify_mode;

  api.ERR_clear_error();
  h->ctx = api.SSL_CTX_new(api.TLS_client_method());
  if (!h->ctx) {
    format_openssl_err(errbuf, sizeof(errbuf), "SSL_CTX_new failed", NULL);
    tls_finalize(h);
    return io_err_str(errbuf);
  }

  api.SSL_CTX_ctrl(h->ctx, LEANDB_SSL_CTRL_SET_MIN_PROTO_VERSION, LEANDB_TLS1_2_VERSION, NULL);
  api.SSL_CTX_ctrl(h->ctx, LEANDB_SSL_CTRL_MODE,
    LEANDB_SSL_MODE_ENABLE_PARTIAL_WRITE | LEANDB_SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER | LEANDB_SSL_MODE_AUTO_RETRY,
    NULL);

  if (verify_mode == 0) {
    api.SSL_CTX_set_verify(h->ctx, LEANDB_SSL_VERIFY_NONE, NULL);
  } else {
    api.SSL_CTX_set_verify(h->ctx, LEANDB_SSL_VERIFY_PEER, NULL);
    if (root_cert && root_cert[0] != '\0' && strcmp(root_cert, "system") != 0) {
      if (api.SSL_CTX_load_verify_locations(h->ctx, root_cert, NULL) <= 0) {
        format_openssl_err(errbuf, sizeof(errbuf), "failed to load sslrootcert", NULL);
        tls_finalize(h);
        return io_err_str(errbuf);
      }
    } else {
      if (api.SSL_CTX_set_default_verify_paths(h->ctx) <= 0) {
        format_openssl_err(errbuf, sizeof(errbuf), "failed to load default system CA certificates", NULL);
        tls_finalize(h);
        return io_err_str(errbuf);
      }
    }
  }

  if (key_pass) {
    size_t plen = strlen(key_pass);
    h->key_pass = (char *)malloc(plen + 1);
    if (!h->key_pass) {
      tls_finalize(h);
      return io_err_str("out of memory allocating key password buffer");
    }
    memcpy(h->key_pass, key_pass, plen + 1);
    api.SSL_CTX_set_default_passwd_cb_userdata(h->ctx, h->key_pass);
    api.SSL_CTX_set_default_passwd_cb(h->ctx, leandb_passwd_cb);
  }

  if (client_cert && client_cert[0] != '\0') {
    if (api.SSL_CTX_use_certificate_chain_file(h->ctx, client_cert) <= 0) {
      format_openssl_err(errbuf, sizeof(errbuf), "failed to load sslcert", NULL);
      tls_finalize(h);
      return io_err_str(errbuf);
    }
  }
  if (client_key && client_key[0] != '\0') {
    if (api.SSL_CTX_use_PrivateKey_file(h->ctx, client_key, LEANDB_SSL_FILETYPE_PEM) <= 0) {
      format_openssl_err(errbuf, sizeof(errbuf), "failed to load sslkey", NULL);
      tls_finalize(h);
      return io_err_str(errbuf);
    }
    if (client_cert && client_cert[0] != '\0') {
      if (api.SSL_CTX_check_private_key(h->ctx) <= 0) {
        format_openssl_err(errbuf, sizeof(errbuf), "sslkey does not match sslcert", NULL);
        tls_finalize(h);
        return io_err_str(errbuf);
      }
    }
  }

  h->ssl = api.SSL_new(h->ctx);
  if (!h->ssl) {
    format_openssl_err(errbuf, sizeof(errbuf), "SSL_new failed", NULL);
    tls_finalize(h);
    return io_err_str(errbuf);
  }

  h->rbio = api.BIO_new(api.BIO_s_mem());
  h->wbio = api.BIO_new(api.BIO_s_mem());
  if (!h->rbio || !h->wbio) {
    if (h->rbio) api.BIO_free(h->rbio);
    if (h->wbio) api.BIO_free(h->wbio);
    h->rbio = NULL;
    h->wbio = NULL;
    tls_finalize(h);
    return io_err_str("BIO_new failed");
  }
  api.BIO_ctrl(h->rbio, LEANDB_BIO_C_SET_BUF_MEM_EOF_RETURN, -1, NULL);
  api.SSL_set_bio(h->ssl, h->rbio, h->wbio);
  api.SSL_set_connect_state(h->ssl);

  if (host[0] != '\0') {
    if (is_ip_literal(host)) {
      if (verify_mode == 2) {
        X509_VERIFY_PARAM *param = api.SSL_get0_param(h->ssl);
        if (!param || api.X509_VERIFY_PARAM_set1_ip_asc(param, host) <= 0) {
          format_openssl_err(errbuf, sizeof(errbuf), "failed to configure TLS IP verification", NULL);
          tls_finalize(h);
          return io_err_str(errbuf);
        }
      }
    } else {
      /* SNI is only ever sent for DNS names (RFC 6066 forbids IP literals). */
      if (api.SSL_ctrl(h->ssl, LEANDB_SSL_CTRL_SET_TLSEXT_HOSTNAME, LEANDB_TLSEXT_NAMETYPE_host_name, (void *)host) <= 0) {
        format_openssl_err(errbuf, sizeof(errbuf), "failed to set TLS SNI host name", NULL);
        tls_finalize(h);
        return io_err_str(errbuf);
      }
      if (verify_mode == 2) {
        X509_VERIFY_PARAM *param = api.SSL_get0_param(h->ssl);
        if (!param) {
          tls_finalize(h);
          return io_err_str("failed to access TLS verification parameters");
        }
        /* Reject partial-label wildcards such as "db*.example.com". */
        api.X509_VERIFY_PARAM_set_hostflags(param, LEANDB_X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
        if (api.SSL_set1_host(h->ssl, host) <= 0) {
          format_openssl_err(errbuf, sizeof(errbuf), "failed to configure TLS hostname verification", NULL);
          tls_finalize(h);
          return io_err_str(errbuf);
        }
      }
    }
  } else if (verify_mode == 2) {
    tls_finalize(h);
    return io_err_str("sslmode=verify-full requires a non-empty host");
  }

  return lean_io_result_mk_ok(lean_alloc_external(g_tls_class, h));
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_feed(b_lean_obj_arg h_obj, b_lean_obj_arg data_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || h->closed || !h->rbio) {
    return io_err_str("TLS handle is closed");
  }
  size_t total = lean_sarray_size(data_obj);
  const uint8_t *ptr = lean_sarray_cptr(data_obj);
  size_t off = 0;
  while (off < total) {
    int chunk = (total - off > 0x3fffffff) ? 0x3fffffff : (int)(total - off);
    int n = api.BIO_write(h->rbio, ptr + off, chunk);
    if (n <= 0) {
      return io_err_str("BIO_write to TLS read buffer failed");
    }
    off += (size_t)n;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_drain(b_lean_obj_arg h_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || !h->wbio) {
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  size_t pend = api.BIO_ctrl_pending(h->wbio);
  if (pend == 0) {
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  lean_obj_res out = lean_alloc_sarray(1, pend, pend);
  uint8_t *dst = lean_sarray_cptr(out);
  size_t off = 0;
  while (off < pend) {
    int want = (pend - off > 0x3fffffff) ? 0x3fffffff : (int)(pend - off);
    int n = api.BIO_read(h->wbio, dst + off, want);
    if (n <= 0) break;
    off += (size_t)n;
  }
  lean_sarray_set_size(out, off);
  return lean_io_result_mk_ok(out);
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_handshake(b_lean_obj_arg h_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || h->closed || !h->ssl) {
    return io_err_str("TLS handle is closed");
  }
  if (h->fatal) {
    return io_err_str("TLS session already failed");
  }
  api.ERR_clear_error();
  int ret = api.SSL_do_handshake(h->ssl);
  if (ret == 1) {
    if (h->verify_mode >= 1) {
      X509 *peer = api.SSL_get_peer_cert(h->ssl);
      if (!peer) {
        h->fatal = 1;
        return io_err_str("TLS server presented no certificate");
      }
      api.X509_free(peer);
      long vr = api.SSL_get_verify_result(h->ssl);
      if (vr != LEANDB_X509_V_OK) {
        const char *vstr = api.X509_verify_cert_error_string(vr);
        char msg[256];
        snprintf(msg, sizeof(msg), "TLS certificate verification failed: %s", vstr ? vstr : "unknown");
        h->fatal = 1;
        return io_err_str(msg);
      }
    }
    return lean_io_result_mk_ok(lean_box(0));
  }
  int err = api.SSL_get_error(h->ssl, ret);
  if (err == LEANDB_SSL_ERROR_WANT_READ) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  if (err == LEANDB_SSL_ERROR_WANT_WRITE) {
    return lean_io_result_mk_ok(lean_box(2));
  }
  return fatal_err(h, "TLS handshake failed");
}

static lean_obj_res mk_u8_usize_pair(uint8_t status, size_t count) {
  lean_obj_res p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(status));
  lean_ctor_set(p, 1, lean_box_usize(count));
  return p;
}

static lean_obj_res mk_u8_ba_pair(uint8_t status, lean_obj_arg ba) {
  lean_obj_res p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(status));
  lean_ctor_set(p, 1, ba);
  return p;
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_write(
    b_lean_obj_arg h_obj,
    b_lean_obj_arg data_obj,
    size_t offset,
    lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || h->closed || !h->ssl) {
    return io_err_str("TLS handle is closed");
  }
  if (h->fatal) {
    return io_err_str("TLS session already failed");
  }
  size_t total = lean_sarray_size(data_obj);
  if (offset >= total) {
    return lean_io_result_mk_ok(mk_u8_usize_pair(0, 0));
  }
  size_t rem = total - offset;
  int to_write = (rem > 0x3fffffff) ? 0x3fffffff : (int)rem;
  const uint8_t *ptr = lean_sarray_cptr(data_obj) + offset;

  api.ERR_clear_error();
  int ret = api.SSL_write(h->ssl, ptr, to_write);
  if (ret > 0) {
    return lean_io_result_mk_ok(mk_u8_usize_pair(0, (size_t)ret));
  }
  int err = api.SSL_get_error(h->ssl, ret);
  if (err == LEANDB_SSL_ERROR_WANT_READ) {
    return lean_io_result_mk_ok(mk_u8_usize_pair(1, 0));
  }
  if (err == LEANDB_SSL_ERROR_WANT_WRITE) {
    return lean_io_result_mk_ok(mk_u8_usize_pair(2, 0));
  }
  if (err == LEANDB_SSL_ERROR_ZERO_RETURN) {
    return lean_io_result_mk_ok(mk_u8_usize_pair(3, 0));
  }
  return fatal_err(h, "TLS write failed");
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_read(
    b_lean_obj_arg h_obj,
    size_t max_bytes,
    lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || h->closed || !h->ssl) {
    return lean_io_result_mk_ok(mk_u8_ba_pair(3, lean_alloc_sarray(1, 0, 0)));
  }
  if (h->fatal) {
    return io_err_str("TLS session already failed");
  }
  if (max_bytes == 0) {
    return lean_io_result_mk_ok(mk_u8_ba_pair(0, lean_alloc_sarray(1, 0, 0)));
  }
  size_t cap = (max_bytes > 65536) ? 65536 : max_bytes;
  lean_obj_res out = lean_alloc_sarray(1, cap, cap);
  uint8_t *dst = lean_sarray_cptr(out);

  api.ERR_clear_error();
  int ret = api.SSL_read(h->ssl, dst, (int)cap);
  if (ret > 0) {
    lean_sarray_set_size(out, (size_t)ret);
    return lean_io_result_mk_ok(mk_u8_ba_pair(0, out));
  }
  lean_dec_ref(out);
  lean_obj_res empty = lean_alloc_sarray(1, 0, 0);
  int err = api.SSL_get_error(h->ssl, ret);
  if (err == LEANDB_SSL_ERROR_WANT_READ) {
    return lean_io_result_mk_ok(mk_u8_ba_pair(1, empty));
  }
  if (err == LEANDB_SSL_ERROR_WANT_WRITE) {
    return lean_io_result_mk_ok(mk_u8_ba_pair(2, empty));
  }
  if (err == LEANDB_SSL_ERROR_ZERO_RETURN) {
    return lean_io_result_mk_ok(mk_u8_ba_pair(3, empty));
  }
  lean_dec_ref(empty);
  return fatal_err(h, "TLS read failed");
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_has_pending(b_lean_obj_arg h_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (!h || h->closed || !h->ssl) {
    return lean_io_result_mk_ok(lean_box(2)); /* EOF */
  }
  if (h->fatal) {
    return io_err_str("TLS session already failed");
  }
  if (api.SSL_pending(h->ssl) > 0) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  uint8_t byte = 0;
  api.ERR_clear_error();
  int ret = api.SSL_peek(h->ssl, &byte, 1);
  if (ret > 0) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  int err = api.SSL_get_error(h->ssl, ret);
  if (err == LEANDB_SSL_ERROR_WANT_READ) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  if (err == LEANDB_SSL_ERROR_WANT_WRITE) {
    return lean_io_result_mk_ok(lean_box(3));
  }
  if (err == LEANDB_SSL_ERROR_ZERO_RETURN) {
    return lean_io_result_mk_ok(lean_box(2));
  }
  return fatal_err(h, "TLS peek failed");
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_shutdown(b_lean_obj_arg h_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (h && !h->closed && !h->fatal && h->ssl) {
    api.ERR_clear_error();
    (void)api.SSL_shutdown(h->ssl);
    api.ERR_clear_error();
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEANDB_TLS_API lean_obj_res leandb_pg_tls_close(b_lean_obj_arg h_obj, lean_obj_arg w) {
  (void)w;
  leandb_tls_handle *h = (leandb_tls_handle *)lean_get_external_data(h_obj);
  if (h) {
    h->closed = 1;
  }
  return lean_io_result_mk_ok(lean_box(0));
}
