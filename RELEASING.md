# Releasing LeanDB

1. Update the package version in `lakefile.lean`, the README pin and `CHANGELOG.md`. Keep `lean-toolchain` and the SQLite dependency in sync.
2. Run `./scripts/release_check.sh --local` for memory and SQLite. For full qualification, set `LEANDB_TEST_PG_URL` to a **disposable** PostgreSQL 16 database and run `./scripts/release_check.sh`. The suite drops tables and metadata. Use a dedicated empty database. Full qualification also runs local TLS fixtures with Python 3 and the OpenSSL CLI.
3. Check the build, the pure import closure, the law and axiom checks, the negative compile tests, the runtime suites and the differential traces. Run `git diff --cached --check` and inspect the complete release tree, including docs, examples and manifests.
4. Push a release branch and verify CI on Linux and macOS. Fast-forward main to the tested revision. Create an annotated tag matching the package version and publish the changelog entry as the GitHub release.
5. Verify the release URL, the tag target and the main branch head.

The library uses the repository's [MIT license](LICENSE).
