# Lean 4 reproduction

Use Linux x86-64 on a native Linux filesystem, Python 3.10 or later with assertions, Bash, curl, GNU tar, zstd, coreutils and unprivileged user/network namespaces (unshare -Urn). Ubuntu 24.04 under WSL2 was used for the recorded run. Start in this directory. Use fresh paths outside the repository.

~~~bash
sha256sum -c SHA256SUMS
bash public-kit/prepare_public.sh "$HOME/public-new"
bash reproduce.sh "$HOME/public-new" "$HOME/cold-new"
~~~

Preparation downloads pinned public dependencies including Lean and Mathlib 4.16.0. The last command builds the project from source, runs its checks and verifies the resulting logs. Look for R160_COLD_FULL_PASS and R160_LOG_INTEGRITY_OK. To inspect inputs first, use a separate output directory:

~~~bash
bash reproduce.sh "$HOME/public-new" "$HOME/check-new" preflight
~~~

## Recorded run and distribution

Appendix C reports the original clean build. Its receipt.json, evidence18b streams, historical driver, c0511.log, c0512.log and two diffs document that run. Historical absolute paths are provenance only. The printed archive hashes identify the original assembly. A fresh build produces a new receipt. The full historical build directory is not distributed.

The public entry in cold160/ reads a flattened source.zip and a reduced R76.zip. Keep both archives intact. The latter contains the exact certificate inputs and four earlier TeX fragments used in regression tests. Cite the signed paper in 01_Paper. Historical assembly scripts inside source.zip are retained for inventory checks. Private coordination notes are replaced by notices and storage identifiers by digest labels. Manifest and input hashes have been recomputed for these changes. See source-comparison.tsv for every path. No project object cache is included.

The release preflight passed with the prepared public dependencies. All 2,273 Lean files match the cold build byte for byte. Its 2,091-module order, compiler options, 29 overlay objects and all 513 check specifications (apart from updated input digests) are preserved. The 332 Python checks of the public bundle were rerun with their original acceptance tests. public-checks.tsv lists the local log digests. The 181 Lean checks and full compilation refer to the archived run. No second full cold build or fresh network download was performed for packaging.
