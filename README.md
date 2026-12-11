# GoldStrongD

An independent, predominantly AI-generated mathematical research artifact on the strong D-property of the **compositional inverse of Gold permutations**.

## Results

Let K be a field of order 2^n, where n is odd and gcd(i,n)=1. Let J be the compositional inverse of x ↦ x^(2^i+1).

- For n ≥ 5, every affine hyperplane contains four distinct points whose input sum is zero and whose J-image sum is any prescribed nonzero field element.
- More generally, for k ≥ 1 and n ≥ 6k+3, the same coverage holds in every affine subspace of codimension k.
- In this range, the number R of unordered four-point subsets representing a prescribed nonzero color satisfies

  `24 m^3 R ≥ (q-E)(q-(m^3-m)W)`,

  where `q=2^n`, `m=2^k`, `W=2^((n+3)/2)`, `j=i mod n`, and `E=2+(m-1)(2*2^min(j,n-j)+4)+(m-1)^2`.

The zero color in the conventional strong D-property is supplied by repeated points. The result concerns compositional inversion, not the multiplicative inverse map.

## Formal verification

Original verified source commit (development repository): `9732f4d9a39c97c3032cb4ca6169bbd5c2157534`.

The original full CI artifact and the successful independent rebuild in this release repository (run 48725132887, attempt 1) each record 38 passing project modules, a successful full build, and 128 audited declarations. The verified release-repository commit is `928bc0bbb5228cc1e7ea2f3dc1c2221a115760c5`. See [final verification and provenance](FINAL_VERIFICATION.md) and [compact final CI evidence](evidence/final-ci/README.md). The audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Principal declarations in `GoldStrongD/Main.lean`:

- `GoldStrongD.gold_inverse_strong_all`
- `GoldStrongD.gold_inverse_high_all`
- `GoldStrongD.gold_inverse_quantitative_all`
- `GoldStrongD.gold_inverse_all_results`

The last declaration constructs the actual inverse and establishes all three results together. The proof uses an analytic argument in large dimensions and explicit kernel-checked certificates in dimensions 5 and 7. Historical notes and comments labelled UNVERIFIED describe earlier development stages, not the status of the verified commit.

## Reproduction

Lean: `leanprover/lean4:v4.37.0-rc2`.
Mathlib: `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
Use the committed `lake-manifest.json`; do not update locked dependencies.

```bash
set -euo pipefail
lean --version
lake exe cache get
lake build
lake env lean GoldStrongD/AxiomAudit.lean | tee axiom-audit.log
python3 scripts/audit_axioms.py axiom-audit.log
```

In GitHub Actions, select `full` when manually dispatching verification; push verification and manual dispatch default to full mode.

## Literature and limitations

The result addresses the problem discussed in C. Carlet and E. Piccione, *On vectorial functions mapping strict affine subspaces of their domain into strict affine subspaces of their co-domain, and the strong D-property*, DOI: https://doi.org/10.3934/amc.2024025. Their correction, published on July 29, 2024, withdrew the original proof for the compositional inverse: https://doi.org/10.3934/amc.2024032.

The English research manuscript is available as [PDF](paper/manuscript.pdf) and [LaTeX source](paper/manuscript.tex). It presents the complete analytic proof, finite boundary cases, and the relation to the formalized statements. Historical priority, human expert review, and peer review remain pending. This is not a solution to the APN single-point modification conjecture.

## Contributions and contact

Mathematical discovery, proof development and formalization were predominantly performed by AI systems. Human contributions include research direction, coordination, verification operations and artifact management. The project is independent; no institutional endorsement is claimed. Feedback is welcome through GitHub Issues.

## Publication snapshot

This repository is a curated release snapshot, not the original Git history. All 38 project Lean files and the three build/lock files are byte-identical to the supplied verified source archive. The workflow defaults to full mode, and documentation was updated. Compact prior CI evidence is in `evidence/original-ci/`. Earlier development records are retained separately by the project maintainer. The fresh full verification succeeded at the commit above. Subsequent release-documentation and checksum updates do not modify Lean sources, locked dependencies, verification scripts or the verified workflow. `SHA256SUMS.txt` covers the release snapshot files other than itself (not the Git history); run `sha256sum -c SHA256SUMS.txt` from the repository root.
