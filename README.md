# verified-ml-dsa-pq-audit-lean

[![Lean 4 CI](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/truth-gate.yml)
[![C++17 & Python CI](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/cpp-python-ci.yml/badge.svg)](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/cpp-python-ci.yml)
[![Citation Check](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean/actions/workflows/citation-check.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25693126.svg)](https://doi.org/10.5281/zenodo.25693126)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-A6CE39.svg)](https://orcid.org/0009-0006-7068-3718)

**Formal Post-Quantum Cryptographic Protocol Audit: Machine-Checked NIST FIPS 204 ML-DSA Primitives, Adversarial Attack Witnesses, and Hybrid E2EE Handshake Invariants in Lean 4**

A zero-dependency Lean 4 (`v4.26.0`) formal audit of the core algebraic primitives of NIST FIPS 204 (ML-DSA / Dilithium) and a domain-separated hybrid post-quantum E2EE handshake state machine, paired with a C++17 and Python cross-language differential verification suite.

## Verified Scope
- **60 audited Lean 4 theorems** using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or `native_decide`.
- **7/7 Lean modules** replayed through external `lean4checker`.
- **20 locked theorem groups** (covering all 35 theorems stated in Section 2 of `paper/main.tex`) bound by the Truth Gate in `PQAudit/Semantics.lean` (`paper/main.tex` SHA-256: `54d619931491b9d72cf84faedac4de7098050f30c110002ebaa7270c80d57a55`).
- **656 C++17 assertions** (`-std=c++17 -O2 -Wall -Wextra -Werror`) and **10 Python pytest groups (1,705 cross-language differential cases)** with zero mismatches.

This development certifies exact integer algebraic invariants, bit-decomposition and hint bounds, NTT butterfly/ring-homomorphism properties, adversarial attack witnesses, and handshake state-machine invariants under an abstract dual-PRF combiner model. It does not claim computational reductions to Module-LWE/Module-SIS or hardware side-channel immunity.

## Repository Layout
```text
PQAudit/
  Params.lean          -- NIST FIPS 204 q, d, n, zeta=1753, inverses, ML-DSA-44/65/87 soundness
  Decompose.lean       -- Power2Round, Decompose, HighBits/LowBits, MakeHint/UseHint, rejection recovery
  NTT.lean             -- CT/GS butterfly & layer round-trip, negacyclic roots, orthogonality, R_q homomorphism
  Protocol.lean        -- Nonce-reuse key recovery, hint-overflow witness, hybrid E2EE handshake & dual-PRF secrecy
  Semantics.lean       -- Truth Gate (formal_claim, independent paper_claim, intended_correspondence)
  VerifyAxioms.lean    -- Standard-axiom audit across all 60 theorems
cpp/
  pq_audit.hpp         -- Header-only C++17 FIPS 204 primitives, 256-pt negacyclic NTT, hybrid handshake
  test_pq_audit.cpp    -- 656 self-test assertions + differential oracle mode (--diff)
python/
  pq_audit.py          -- Reference Python implementation & parameter-summary CLI
  test_pq_audit.py     -- pytest differential suite (1,705 cross-language cases)
paper/
  main.tex             -- 5-page LaTeX manuscript
  references.bib       -- 12-entry scholarly bibliography
  main.pdf             -- Compiled manuscript
scripts/
  verify-lock.sh       -- End-to-end Truth Gate + axiom verification script
  verify_truth_gate.py -- Lock hash, source-hygiene, wording-gate, and axiom-log verifier
  citation_check.py    -- Reusable CITATION.cff, README, and bibliography checker
skill/
  SKILL.md             -- Drop-in reusable agent skill for operating this audit suite
examples/
  audit_summary.json   -- Sample CLI output from python3 python/pq_audit.py --summary
```

## Quick Verification
```bash
# 1. Lean 4 build, Truth Gate lock, and 60-theorem axiom audit
bash scripts/verify-lock.sh

# 2. External lean4checker kernel replay across all 7 modules
lake exe lean4checker PQAudit PQAudit.Params PQAudit.Decompose PQAudit.NTT PQAudit.Protocol PQAudit.Semantics PQAudit.VerifyAxioms

# 3. C++17 self-test (656 assertions) and Python differential pytest suite (1,705 cases)
g++ -std=c++17 -O2 -Wall -Wextra -Werror cpp/test_pq_audit.cpp -o cpp/test_pq_audit
./cpp/test_pq_audit
PYTHONPATH=python pytest -v python/test_pq_audit.py

# 4. Citation and bibliography checks
cffconvert --validate
python3 scripts/citation_check.py --check
```

## Citation

If you use this repository or manuscript, please cite `CITATION.cff` or the BibTeX entry below.

- **Zenodo DOI:** [10.5281/zenodo.25693126](https://doi.org/10.5281/zenodo.25693126) (version 1.0.0, December 27, 2026; record [https://zenodo.org/records/25693126](https://zenodo.org/records/25693126)). Concept DOI: [10.5281/zenodo.25693125](https://doi.org/10.5281/zenodo.25693125).

```bibtex
@software{frohman2026mldsapqaudit,
  author       = {Frohman, Benjamin Stanley},
  title        = {Formal Post-Quantum Cryptographic Protocol Audit: Machine-Checked NIST FIPS 204 ML-DSA Primitives, Adversarial Attack Witnesses, and Hybrid E2EE Handshake Invariants in Lean 4},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  license      = {Apache-2.0},
  url          = {https://github.com/BenFrohman/verified-ml-dsa-pq-audit-lean},
  doi          = {10.5281/zenodo.25693126},
  note         = {ORCID: 0009-0006-7068-3718; Concept DOI: 10.5281/zenodo.25693125}
}
```

## License
Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
