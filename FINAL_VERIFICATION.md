# Final verification and release provenance

## Verified source snapshot

- Original development commit: `9732f4d9a39c97c3032cb4ca6169bbd5c2157534`.
- Verified release-repository commit: `928bc0bbb5228cc1e7ea2f3dc1c2221a115760c5`.
- Downloaded GitHub source ZIP SHA-256: `d330107596854f487e4fccfda2ab313c5128e9f9904d9e99965ccc0a4d43b05a`.
- Final CI ZIP SHA-256: `ce4859dc7353663bcf34567f9b952b9edf50499f4fee7774b45800cc380f08e6`.
- CI run: [48725132887, attempt 1](https://github.com/jztdjfcsdj/gold-inverse-strong-d/actions/runs/48725132887).

The downloaded source ZIP records the same commit as the final CI artifact. Bytewise comparison against the original development ZIP confirms all 38 project Lean files, three build/lock files, and four verification scripts are unchanged. The final CI artifact's lake-manifest.json matches the downloaded source byte for byte. The final axiom audit log matches the original audit log byte for byte.

## Recorded verification

- Full mode; 38 module status entries PASS; Source Guard, Lean Build, Full Build and Axiom Audit PASS.
- Full build: 18,429 tasks reported successful.
- Axiom audit: 128 declarations; aggregate theorem `GoldStrongD.gold_inverse_all_results` depends only on `propext`, `Classical.choice`, `Quot.sound`.
- Lean 4.37.0-rc2; Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
- The run is successful according to the supplied Actions screenshot. No new Lean compilation was performed during this source audit.

## Publication changes

The post-verification update adds compact final CI records and updates documentation and checksums only. It does not change any Lean files, lock files, verification scripts or the CI workflow. The old root checksum list had two stale entries: the changed workflow and an omitted `.gitignore`. The new list reflects the actual downloaded tree plus this update, excluding itself. The optional `.gitignore` remains absent; do not commit local build artifacts.

The earlier acceptance audit is a historical record. Human expert review, historical priority and full redistribution-rights and privacy clearance remain distinct from formal verification. A basic scan of the downloaded snapshot and selected compact logs found no obvious personal email or token patterns; this is not a full privacy audit, and Git commit author metadata is not present in a source ZIP. The project does not claim to solve the APN single-point modification conjecture.
