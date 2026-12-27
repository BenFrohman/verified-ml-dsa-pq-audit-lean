#pragma once

#include <array>
#include <cstdint>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace pq_audit {

constexpr int64_t Q = 8380417;
constexpr int64_t D_BITS = 13;
constexpr int64_t N_DIM = 256;
constexpr int64_t ZETA = 1753;
constexpr int64_t INV_ZETA = 731434;
constexpr int64_t INV_256 = 8347681;
constexpr int64_t INV_2 = 4190209;

struct MLDSAParams {
    const char* name;
    int64_t k;
    int64_t l;
    int64_t eta;
    int64_t tau;
    int64_t beta;
    int64_t gamma1;
    int64_t gamma2;
    int64_t omega;
};

constexpr MLDSAParams MLDSA44{"ML-DSA-44", 4, 4, 2, 39, 78, 131072, 95232, 80};
constexpr MLDSAParams MLDSA65{"ML-DSA-65", 6, 5, 4, 49, 196, 524288, 261888, 55};
constexpr MLDSAParams MLDSA87{"ML-DSA-87", 8, 7, 2, 60, 120, 524288, 261888, 75};

inline int64_t emod(int64_t a, int64_t m) {
    int64_t r = a % m;
    return r < 0 ? r + m : r;
}

inline int64_t mod_q(int64_t a) {
    return emod(a, Q);
}

inline int64_t pow_mod(int64_t base, int64_t exp, int64_t m = Q) {
    int64_t res = 1 % m;
    int64_t b = emod(base, m);
    int64_t e = exp;
    while (e > 0) {
        if (e & 1) res = (res * b) % m;
        b = (b * b) % m;
        e >>= 1;
    }
    return res;
}

inline int64_t inv_mod_q(int64_t a) {
    int64_t am = mod_q(a);
    if (am == 0) throw std::invalid_argument("zero has no inverse mod q");
    return pow_mod(am, Q - 2, Q);
}

inline int64_t mod_plus_minus(int64_t r, int64_t h) {
    int64_t alpha = 2 * h;
    int64_t rp = emod(r, alpha);
    return (rp > h) ? (rp - alpha) : rp;
}

inline std::pair<int64_t, int64_t> power2round(int64_t r) {
    int64_t r0 = mod_plus_minus(r, 4096);
    int64_t r1 = (r - r0) / 8192;
    return {r1, r0};
}

inline std::pair<int64_t, int64_t> decompose(int64_t gamma2, int64_t r) {
    int64_t r_plus = mod_q(r);
    int64_t r0 = mod_plus_minus(r_plus, gamma2);
    if (r_plus - r0 == Q - 1) {
        return {0, r0 - 1};
    }
    return {(r_plus - r0) / (2 * gamma2), r0};
}

inline int64_t high_bits(int64_t gamma2, int64_t r) {
    return decompose(gamma2, r).first;
}

inline int64_t low_bits(int64_t gamma2, int64_t r) {
    return decompose(gamma2, r).second;
}

inline bool make_hint(int64_t gamma2, int64_t z, int64_t r) {
    return high_bits(gamma2, r) != high_bits(gamma2, r + z);
}

inline int64_t use_hint(int64_t gamma2, bool h, int64_t r) {
    int64_t m = (Q - 1) / (2 * gamma2);
    auto [r1, r0] = decompose(gamma2, r);
    if (!h) return r1;
    if (r0 > 0) return emod(r1 + 1, m);
    return emod(r1 - 1, m);
}

// 256-point negacyclic NTT over Z_q[X]/(X^256 + 1) using FIPS 204 zeta = 1753.
inline uint8_t bitrev8(uint8_t x) {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) {
        r = static_cast<uint8_t>((r << 1) | ((x >> i) & 1));
    }
    return r;
}

inline std::array<int64_t, 256> make_zetas() {
    std::array<int64_t, 256> z{};
    for (int i = 0; i < 256; ++i) {
        z[static_cast<size_t>(i)] = pow_mod(ZETA, bitrev8(static_cast<uint8_t>(i)), Q);
    }
    return z;
}

inline std::array<int64_t, 256> ntt_forward(std::array<int64_t, 256> a) {
    static const auto zetas = make_zetas();
    for (auto& v : a) v = mod_q(v);
    int k = 0;
    for (int len = 128; len >= 1; len >>= 1) {
        for (int start = 0; start < 256; start += 2 * len) {
            int64_t w = zetas[static_cast<size_t>(++k)];
            for (int j = start; j < start + len; ++j) {
                int64_t t = (w * a[static_cast<size_t>(j + len)]) % Q;
                a[static_cast<size_t>(j + len)] = mod_q(a[static_cast<size_t>(j)] - t);
                a[static_cast<size_t>(j)] = mod_q(a[static_cast<size_t>(j)] + t);
            }
        }
    }
    return a;
}

inline std::array<int64_t, 256> ntt_inverse(std::array<int64_t, 256> a) {
    static const auto zetas = make_zetas();
    for (auto& v : a) v = mod_q(v);
    int k = 256;
    for (int len = 1; len < 256; len <<= 1) {
        for (int start = 0; start < 256; start += 2 * len) {
            int64_t w = mod_q(-zetas[static_cast<size_t>(--k)]);
            for (int j = start; j < start + len; ++j) {
                int64_t t = a[static_cast<size_t>(j)];
                a[static_cast<size_t>(j)] = mod_q(t + a[static_cast<size_t>(j + len)]);
                a[static_cast<size_t>(j + len)] = mod_q(w * (t - a[static_cast<size_t>(j + len)]));
            }
        }
    }
    for (auto& v : a) v = mod_q(v * INV_256);
    return a;
}

inline std::array<int64_t, 256> poly_mul_negacyclic_schoolbook(
    const std::array<int64_t, 256>& a,
    const std::array<int64_t, 256>& b
) {
    std::array<int64_t, 256> c{};
    for (size_t i = 0; i < 256; ++i) {
        for (size_t j = 0; j < 256; ++j) {
            int64_t prod = (mod_q(a[i]) * mod_q(b[j])) % Q;
            if (i + j < 256) {
                c[i + j] = mod_q(c[i + j] + prod);
            } else {
                c[i + j - 256] = mod_q(c[i + j - 256] - prod);
            }
        }
    }
    return c;
}

inline int64_t recover_s1_from_nonce_reuse(
    int64_t z1, int64_t z2, int64_t c1, int64_t c2
) {
    int64_t diff_c = mod_q(c1 - c2);
    int64_t inv_diff = inv_mod_q(diff_c);
    return mod_q(mod_q(z1 - z2) * inv_diff);
}

inline bool valid_hint_weight(int64_t omega, const std::vector<bool>& hints) {
    int64_t cnt = 0;
    for (bool h : hints) {
        if (h) ++cnt;
    }
    return cnt <= omega;
}

enum class ProtocolMode : uint8_t { ClassicalOnly = 0, HybridPQ = 1 };

enum class HandshakeError : uint8_t {
    None = 0,
    DowngradeAttempt = 1,
    ContextMismatch = 2,
    InvalidSignature = 3,
    ReplayDetected = 4
};

struct Transcript {
    std::vector<uint32_t> ctx;
    ProtocolMode mode;
    uint32_t alg_id;
    std::vector<uint32_t> pk_cl;
    std::vector<uint32_t> pk_pq;
    std::vector<uint32_t> ct_pq;
    uint64_t nonce;
    uint64_t epoch;
};

struct HandshakePolicy {
    bool require_hybrid;
    std::vector<uint32_t> expected_ctx;
};

struct HandshakeState {
    uint64_t last_epoch{0};
    std::set<uint64_t> seen_nonces;
};

inline std::vector<uint64_t> encode_transcript(const Transcript& t) {
    std::vector<uint64_t> out;
    auto push_field = [&](const std::vector<uint32_t>& f) {
        out.push_back(static_cast<uint64_t>(f.size()));
        for (uint32_t v : f) out.push_back(static_cast<uint64_t>(v));
    };
    push_field(t.ctx);
    out.push_back(static_cast<uint64_t>(t.mode));
    out.push_back(static_cast<uint64_t>(t.alg_id));
    push_field(t.pk_cl);
    push_field(t.pk_pq);
    push_field(t.ct_pq);
    out.push_back(t.nonce);
    out.push_back(t.epoch);
    return out;
}

inline HandshakeError verify_handshake(
    const HandshakePolicy& policy,
    HandshakeState& st,
    const Transcript& t,
    bool sig_valid
) {
    if (policy.require_hybrid && t.mode == ProtocolMode::ClassicalOnly) {
        return HandshakeError::DowngradeAttempt;
    }
    if (t.ctx != policy.expected_ctx) {
        return HandshakeError::ContextMismatch;
    }
    if (!sig_valid) {
        return HandshakeError::InvalidSignature;
    }
    if (t.epoch <= st.last_epoch || st.seen_nonces.count(t.nonce) > 0) {
        return HandshakeError::ReplayDetected;
    }
    st.last_epoch = t.epoch;
    st.seen_nonces.insert(t.nonce);
    return HandshakeError::None;
}

}  // namespace pq_audit
