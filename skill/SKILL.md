---
name: verified-ml-dsa-pq-audit
description: Run and verify the Lean 4, C++17, and Python NIST FIPS 204 ML-DSA and Hybrid PQ E2EE Handshake formal audit suite.
---

# Verified ML-DSA & Hybrid PQ E2EE Protocol Audit

Use this skill to reproduce the formal Lean 4 proofs, Truth Gate lock, external `lean4checker` replay, and C++17/Python differential verification suite in `BenFrohman/verified-ml-dsa-pq-audit-lean`.

## Commands
1. **Lean 4 Truth Gate & Axiom Audit:**
   ```bash
   bash scripts/verify-lock.sh
   ```
2. **External Kernel Replay:**
   ```bash
   lake exe lean4checker PQAudit PQAudit.Params PQAudit.Decompose PQAudit.NTT PQAudit.Protocol PQAudit.Semantics PQAudit.VerifyAxioms
   ```
3. **C++17 & Python Differential Suite:**
   ```bash
   g++ -std=c++17 -O2 -Wall -Wextra -Werror cpp/test_pq_audit.cpp -o cpp/test_pq_audit
   ./cpp/test_pq_audit
   PYTHONPATH=python pytest -v python/test_pq_audit.py
   ```
4. **Parameter Summary CLI:**
   ```bash
   python3 python/pq_audit.py --summary
   ```
