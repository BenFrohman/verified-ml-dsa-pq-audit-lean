#include "pq_audit.hpp"

#include <cstdlib>
#include <iostream>
#include <random>
#include <string>

using namespace pq_audit;

static int g_assertions = 0;

#define CHECK(cond)                                                          \
    do {                                                                     \
        ++g_assertions;                                                      \
        if (!(cond)) {                                                       \
            std::cerr << "FAIL at line " << __LINE__ << ": " #cond << "\n"; \
            return 1;                                                        \
        }                                                                    \
    } while (0)

static int run_diff_mode() {
    // Reads lines: "P2R r" or "DEC gamma2 r z" or "NTT seed"
    std::string op;
    while (std::cin >> op) {
        if (op == "P2R") {
            int64_t r;
            std::cin >> r;
            auto [r1, r0] = power2round(r);
            std::cout << r1 << " " << r0 << "\n";
        } else if (op == "DEC") {
            int64_t g2, r, z;
            std::cin >> g2 >> r >> z;
            auto [r1, r0] = decompose(g2, r);
            bool h = make_hint(g2, z, r);
            int64_t uh = use_hint(g2, h, r);
            std::cout << r1 << " " << r0 << " " << (h ? 1 : 0) << " " << uh << "\n";
        } else if (op == "NTT") {
            uint64_t seed;
            std::cin >> seed;
            std::mt19937_64 rng(seed);
            std::array<int64_t, 256> a{}, b{};
            for (size_t i = 0; i < 256; ++i) {
                a[i] = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
                b[i] = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
            }
            auto ah = ntt_forward(a);
            auto bh = ntt_forward(b);
            std::array<int64_t, 256> ch{};
            for (size_t i = 0; i < 256; ++i) ch[i] = (ah[i] * bh[i]) % Q;
            auto c_ntt = ntt_inverse(ch);
            auto c_ref = poly_mul_negacyclic_schoolbook(a, b);
            auto a_rt = ntt_inverse(ah);
            bool ok = (a_rt == a) && (c_ntt == c_ref);
            std::cout << (ok ? 1 : 0) << " " << c_ntt[0] << " " << c_ntt[255] << "\n";
        }
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc > 1 && std::string(argv[1]) == "--diff") {
        return run_diff_mode();
    }

    // 1. Field & root-of-unity checks
    CHECK(Q == (1LL << 23) - (1LL << 13) + 1);
    CHECK(pow_mod(ZETA, 256) == Q - 1);
    CHECK(pow_mod(ZETA, 512) == 1);
    CHECK((ZETA * INV_ZETA) % Q == 1);
    CHECK((N_DIM * INV_256) % Q == 1);
    CHECK((2 * INV_2) % Q == 1);

    // 2. Official parameter set checks
    for (const auto& p : {MLDSA44, MLDSA65, MLDSA87}) {
        CHECK(p.beta == p.tau * p.eta);
        CHECK((Q - 1) % (2 * p.gamma2) == 0);
        CHECK(p.beta < p.gamma1);
        CHECK(p.beta < p.gamma2);
        CHECK(2 * p.gamma2 < Q);
        // Hint overflow failure witness
        bool h_bad = make_hint(p.gamma2, p.gamma2 + 1, 0);
        CHECK(use_hint(p.gamma2, h_bad, 0) != high_bits(p.gamma2, p.gamma2 + 1));
        std::vector<bool> over(static_cast<size_t>(p.omega + 1), true);
        CHECK(!valid_hint_weight(p.omega, over));
    }

    // 3. Power2Round & Decompose & MakeHint/UseHint invariants
    std::mt19937_64 rng(0x2042026ULL);
    for (int i = 0; i < 60; ++i) {
        int64_t r = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
        auto [r1, r0] = power2round(r);
        CHECK(r1 * 8192 + r0 == r);
        CHECK(r0 > -4096 && r0 <= 4096);
    }

    for (const auto& p : {MLDSA44, MLDSA65, MLDSA87}) {
        int64_t m = (Q - 1) / (2 * p.gamma2);
        for (int i = 0; i < 40; ++i) {
            int64_t r = (i == 0) ? (Q - 1) : (i == 1) ? (Q - p.gamma2) : static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
            int64_t z = static_cast<int64_t>(rng() % static_cast<uint64_t>(2 * p.gamma2 + 1)) - p.gamma2;
            auto [r1, r0] = decompose(p.gamma2, r);
            CHECK(mod_q(r1 * 2 * p.gamma2 + r0) == mod_q(r));
            CHECK(r1 >= 0 && r1 < m);
            CHECK(r0 >= -p.gamma2 && r0 <= p.gamma2);
            bool h = make_hint(p.gamma2, z, r);
            CHECK(use_hint(p.gamma2, h, r) == high_bits(p.gamma2, r + z));
        }
    }

    // 4. 256-point negacyclic NTT round-trip & polynomial multiplication homomorphism
    for (int trial = 0; trial < 5; ++trial) {
        std::array<int64_t, 256> a{}, b{};
        for (size_t i = 0; i < 256; ++i) {
            a[i] = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
            b[i] = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
        }
        auto ah = ntt_forward(a);
        auto bh = ntt_forward(b);
        CHECK(ntt_inverse(ah) == a);
        std::array<int64_t, 256> ch{};
        for (size_t i = 0; i < 256; ++i) ch[i] = (ah[i] * bh[i]) % Q;
        CHECK(ntt_inverse(ch) == poly_mul_negacyclic_schoolbook(a, b));
    }

    // 5. Nonce-reuse secret key recovery
    for (int trial = 0; trial < 10; ++trial) {
        int64_t y = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
        int64_t s1 = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
        int64_t c1 = static_cast<int64_t>(rng() % static_cast<uint64_t>(Q));
        int64_t c2 = (c1 + 1 + static_cast<int64_t>(rng() % 1000)) % Q;
        int64_t z1 = mod_q(y + c1 * s1);
        int64_t z2 = mod_q(y + c2 * s1);
        CHECK(recover_s1_from_nonce_reuse(z1, z2, c1, c2) == s1);
    }

    // 6. Hybrid E2EE handshake state machine (downgrade, domain separation, replay)
    HandshakePolicy policy{true, {1, 2, 3}};
    HandshakeState st{};
    Transcript t_cl{{1, 2, 3}, ProtocolMode::ClassicalOnly, 1, {9}, {}, {}, 42, 1};
    Transcript t_hy{{1, 2, 3}, ProtocolMode::HybridPQ, 2, {9}, {7, 8}, {5}, 42, 1};
    CHECK(encode_transcript(t_cl) != encode_transcript(t_hy));
    CHECK(verify_handshake(policy, st, t_cl, true) == HandshakeError::DowngradeAttempt);
    CHECK(verify_handshake(policy, st, t_hy, true) == HandshakeError::None);
    CHECK(st.last_epoch == 1);
    CHECK(verify_handshake(policy, st, t_hy, true) == HandshakeError::ReplayDetected);
    Transcript t_old_epoch{{1, 2, 3}, ProtocolMode::HybridPQ, 2, {9}, {7, 8}, {5}, 99, 1};
    CHECK(verify_handshake(policy, st, t_old_epoch, true) == HandshakeError::ReplayDetected);
    Transcript t_reused_nonce{{1, 2, 3}, ProtocolMode::HybridPQ, 2, {9}, {7, 8}, {5}, 42, 2};
    CHECK(verify_handshake(policy, st, t_reused_nonce, true) == HandshakeError::ReplayDetected);
    Transcript t_next{{1, 2, 3}, ProtocolMode::HybridPQ, 2, {9}, {7, 8}, {5}, 100, 2};
    CHECK(verify_handshake(policy, st, t_next, true) == HandshakeError::None);
    CHECK(st.last_epoch == 2);

    std::cout << "[PASS] C++17 PQAudit self-test: " << g_assertions << " assertions passed.\n";
    return 0;
}
