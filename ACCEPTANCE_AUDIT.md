# GoldStrongD independent acceptance audit

## Scope
Reviewed the two supplied ZIPs, source definitions, R11 mathematical target, principal Lean statements, full CI evidence and low-dimensional witness tables. No fresh Lean build or remote Git checkout was performed.

## Evidence
- Source ZIP SHA256: `39ca406a15c51bc271fbc0cebcb9fd0936a4d49b94c5d1489b01f48e2616d1c1`.
- Evidence ZIP SHA256: `dc485b30592b904b36ea7081663c23c29bdd8fe99f181150b02c3047bfc39922`.
- ZIP CRC checks passed; all 85 source checksum entries matched.
- CI recorded project commit `9732f4d9a39c97c3032cb4ca6169bbd5c2157534`, full mode, 38 passing project modules; 18,429 successful build jobs.
- Module set matches all project Lean sources (excluding lakefile).
- Manifest matches byte for byte across archives; Lean 4.37.0-rc2, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
- All 128 unique axiom output names exactly match the 128 `#print axioms` requests. Union of dependencies: propext, Classical.choice, Quot.sound.
- Independently parsed actual Lean certificate tables and rechecked polynomial irreducibility, permutations, ordering/distinctness, XOR conditions and hyperplane membership using binary polynomial multiplication and exponentiation. All 248 n=5 and 1524 n=7 rows passed. These are hyperplane/exponent instances, not necessarily distinct unordered planes.
- Target definitions and `Main.lean` match R11 coverage and integer quantitative inequality. The aggregate result proves existence of a two-sided inverse and all coverage results under the original hypotheses. Nonzero colors suffice because repeated pairs supply zero in the conventional definition.
- Basic pattern scan found no emails, obvious non-runner home paths, or common API-token patterns in archive text. Not an exhaustive privacy or redistribution-rights audit.

## Literature
2024-07-29 correction: https://doi.org/10.3934/amc.2024032 explicitly states the compositional inverse problem remains open. Targeted searches for subsequent solutions did not identify one; not a comprehensive novelty determination.

## Decision
Accept as a CI-verified mathematical artifact, pending exact remote commit/tree match and publication checks. Do not alter verified Lean sources just to remove historical UNVERIFIED comments. README is obsolete; replace it separately, preserve historical records, add authorized license and AI contribution disclosure, and archive CI evidence. Publish a versioned research artifact without awaiting a finished paper. No claim of historical priority or peer review. No remote changes were made.
