#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "${1:-}" != "--local" ]]; then
  : "${LEANDB_TEST_PG_URL:?Set a disposable PostgreSQL database URL. Tests DROP tables. Use --local to skip PostgreSQL.}"
  export LEANDB_TEST_TLS=1
else
  unset LEANDB_TEST_PG_URL
fi
export LEAN_ABORT_ON_PANIC=1
lake build LeanDbData LeanDbSqlite LeanDbPostgres LeanDb ExamplesV1 DataClosure CheckAxioms leandb_v1_tests
test "$(lake env lean --run examples/Books.lean)" = 1
python3 scripts/check_negative_compile.py
.lake/build/bin/leandb_v1_tests
