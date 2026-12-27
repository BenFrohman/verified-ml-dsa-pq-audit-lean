# Truth Gate (Semantics Lock)

This repository enforces a mandatory Lean 4 Semantics Lock (`PQAudit/Semantics.lean`) verified by `scripts/verify-lock.sh` and `.github/workflows/truth-gate.yml`.

## What Is Locked
- `PQAudit.formal_claim` (SHA-256: `d840561653203452f71842b6e4fc56c17fbfdf20ce3b4296f1d5fb7c8fd868a7`) bundles all 20 theorem groups (35 individual theorems) stated in Section 2 of `paper/main.tex`, proved across `Params.lean`, `Decompose.lean`, `NTT.lean`, and `Protocol.lean`: (1) FIPS 204 modulus `q = 8380417 = 2^23 - 2^13 + 1`, primitive 512th root `zeta = 1753`, modular inverses, and parameter soundness for ML-DSA-44, ML-DSA-65, and ML-DSA-87; (2) `Power2Round` reconstruction, centered bounds, and uniqueness, `Decompose` modular reconstruction and wrap-around bounds, `MakeHint`/`UseHint` soundness for `|z| <= gamma2`, constructive failure witness for `|z| > gamma2`, and rejection-sampling recovery; (3) Cooley-Tukey / Gentleman-Sande NTT butterfly and layer round-trip, negacyclic evaluation roots, root-of-unity orthogonality, and ring-homomorphism factoring through `R_q = Z_q[X]/(X^n + 1)`; and (4) exact algebraic nonce-reuse key recovery, hint-overflow rejection, injective transcript framing, downgrade resistance, epoch/nonce replay rejection, and dual-PRF hybrid combiner secrecy.
- `PQAudit.paper_claim` (SHA-256: `0474e0fe9156ad905ff1a94f7b8ce012a22021d604c36c3004b6ac092bf00a43`) is an independent, literal Lean 4 transcription of the verbatim English claim in Section 2 of `paper/main.tex` (SHA-256: `54d619931491b9d72cf84faedac4de7098050f30c110002ebaa7270c80d57a55`), written directly from the paper specification without referencing `formal_claim`.
- `PQAudit.intended_correspondence : formal_claim ↔ paper_claim` proves equivalence by explicit componentwise reasoning (never `Iff.rfl` or `rfl`).
- `PQAudit.paper_claim_proved : paper_claim` transports the machine-checked proof across `intended_correspondence`.

## Verification Command
```bash
bash scripts/verify-lock.sh
```

All 60 audited theorems depend strictly on the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and all 7 Lean modules pass external `lean4checker` kernel replay.
