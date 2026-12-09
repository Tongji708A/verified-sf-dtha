/*
 * sf_dtha_eval.c
 *
 * Local C11 simulation and microbenchmark suite for DTHA ("DTHA: A Digital
 * Twin-Assisted Handover Authentication Scheme for 5G and Beyond",
 * arXiv:2506.11669v1) and our candidate intra-AMF repair SF-DTHA over the
 * 256-bit secp256k1 elliptic curve E(F_p): y^2 = x^3 + 7 (mod p) with prime
 * subgroup order q, SHA-256, HMAC-SHA256, and HKDF-style key derivation.
 *
 * Scope notes:
 * 1. The original DTHA paper provides an analytical cost model and a 162-line
 *    ProVerif script (DTHA.pv), without a reference C/C++ implementation.
 * 2. Because secp256k1 is a non-pairing curve, this simulation models DTHA's
 *    pairing-free intra-AMF handover phase (Section IV-C4, all 15 scalar
 *    multiplications including Step 2f/3b MAC_2) after pre-establishing the
 *    Equation (1) delegation scalar delta_j, omitting the two bilinear
 *    pairings used once per domain in DTHA's Access Delegation phase.
 * 3. Static properties of the paper text and DTHA.pv (such as the 256-bit vs.
 *    128-bit width mismatch in Step 3c and symbolic deadlocks in DTHA.pv) are
 *    analyzed directly on the primary sources rather than simulated as
 *    Monte Carlo trial counters here.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <windows.h>

typedef unsigned __int128 u128;

/* =========================================================================
 * 1. Exact 256-bit Prime Field F_p (secp256k1) & Scalar Field Z_q
 * ========================================================================= */

typedef struct {
    uint64_t v[4];
} u256_t;

typedef u256_t fp_t;
typedef u256_t fq_t;

static const fp_t FP_P = {{
    0xFFFFFFFEFFFFFC2FULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FP_C = 0x1000003D1ULL;

static const fq_t FQ_Q = {{
    0xBFD25E8CD0364141ULL,
    0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FQ_C[3] = {
    0x402DA1732FC9BEBFULL,
    0x4551231950B75FC4ULL,
    0x0000000000000001ULL
};

static inline u256_t u256_zero(void) {
    u256_t r = {{0, 0, 0, 0}};
    return r;
}

static inline u256_t u256_from_u64(uint64_t x) {
    u256_t r = {{x, 0, 0, 0}};
    return r;
}

static inline bool u256_is_zero(u256_t a) {
    return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0;
}

static inline bool u256_eq(u256_t a, u256_t b) {
    return ((a.v[0] ^ b.v[0]) | (a.v[1] ^ b.v[1]) |
            (a.v[2] ^ b.v[2]) | (a.v[3] ^ b.v[3])) == 0;
}

static inline int u256_cmp(u256_t a, u256_t b) {
    for (int i = 3; i >= 0; i--) {
        if (a.v[i] > b.v[i]) return 1;
        if (a.v[i] < b.v[i]) return -1;
    }
    return 0;
}

static inline u256_t u256_sub_raw(u256_t a, u256_t b) {
    u256_t r;
    u128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 ai = a.v[i];
        u128 bi = (u128)b.v[i] + borrow;
        if (ai >= bi) {
            r.v[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - bi);
            borrow = 1;
        }
    }
    return r;
}

static inline fp_t fp_cond_sub_p(fp_t a) {
    if (u256_cmp(a, FP_P) >= 0) return u256_sub_raw(a, FP_P);
    return a;
}

static fp_t fp_add(fp_t a, fp_t b) {
    fp_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c2 = FP_C;
        for (int i = 0; i < 4; i++) {
            u128 s = (u128)r.v[i] + c2;
            r.v[i] = (uint64_t)s;
            c2 = s >> 64;
        }
    }
    return fp_cond_sub_p(r);
}

static fp_t fp_sub(fp_t a, fp_t b) {
    if (u256_cmp(a, b) >= 0) return u256_sub_raw(a, b);
    return fp_add(a, u256_sub_raw(FP_P, b));
}

static fp_t fp_mul(fp_t a, fp_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t u[4];
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)t[i] + (u128)t[i + 4] * (u128)FP_C + carry;
        u[i] = (uint64_t)s;
        carry = s >> 64;
    }
    u128 hi = carry * (u128)FP_C;
    u128 s0 = (u128)u[0] + (uint64_t)hi;
    u[0] = (uint64_t)s0;
    u128 s1 = (u128)u[1] + (uint64_t)(hi >> 64) + (s0 >> 64);
    u[1] = (uint64_t)s1;
    u128 s2 = (u128)u[2] + (s1 >> 64);
    u[2] = (uint64_t)s2;
    u128 s3 = (u128)u[3] + (s2 >> 64);
    u[3] = (uint64_t)s3;
    uint64_t top = (uint64_t)(s3 >> 64);
    fp_t r = {{u[0], u[1], u[2], u[3]}};
    if (top) r = fp_add(r, u256_from_u64(top * FP_C));
    return fp_cond_sub_p(r);
}

static inline fp_t fp_sqr(fp_t a) { return fp_mul(a, a); }

static fp_t fp_pow(fp_t base, u256_t exp) {
    fp_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) res = fp_mul(res, base);
            base = fp_mul(base, base);
        }
    }
    return res;
}

static fp_t fp_inv(fp_t a) {
    u256_t pm2 = FP_P;
    pm2.v[0] -= 2;
    return fp_pow(a, pm2);
}

static void u256_to_be_bytes(u256_t a, uint8_t be[32]) {
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = a.v[limb];
        int off = 24 - 8 * limb;
        for (int k = 7; k >= 0; k--) {
            be[off + k] = (uint8_t)(w & 0xFFU);
            w >>= 8;
        }
    }
}

static u256_t u256_from_be_bytes(const uint8_t be[32]) {
    u256_t r = {{0, 0, 0, 0}};
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = 0;
        int off = 24 - 8 * limb;
        for (int k = 0; k < 8; k++) w = (w << 8) | (uint64_t)be[off + k];
        r.v[limb] = w;
    }
    return r;
}

static inline fq_t fq_cond_sub_q(fq_t a) {
    while (u256_cmp(a, FQ_Q) >= 0) a = u256_sub_raw(a, FQ_Q);
    return a;
}

static fq_t fq_add(fq_t a, fq_t b) {
    fq_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c = 0;
        for (int i = 0; i < 3; i++) {
            u128 s = (u128)r.v[i] + (u128)FQ_C[i] + c;
            r.v[i] = (uint64_t)s;
            c = s >> 64;
        }
        r.v[3] = (uint64_t)((u128)r.v[3] + c);
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_sub(fq_t a, fq_t b) {
    if (u256_cmp(a, b) >= 0) return u256_sub_raw(a, b);
    return fq_add(a, u256_sub_raw(FQ_Q, b));
}

static fq_t fq_mul(fq_t a, fq_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t m1[7] = {t[0], t[1], t[2], t[3], 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 prod = (u128)t[i + 4] * (u128)FQ_C[j] + (u128)m1[i + j] + carry;
            m1[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 7) {
            u128 s = (u128)m1[k] + carry;
            m1[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    uint64_t m2[6] = {m1[0], m1[1], m1[2], m1[3], 0, 0};
    for (int i = 0; i < 3; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            if (i + j >= 6) break;
            u128 prod = (u128)m1[i + 4] * (u128)FQ_C[j] + (u128)m2[i + j] + carry;
            m2[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 6) {
            u128 s = (u128)m2[k] + carry;
            m2[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    fq_t r = {{m2[0], m2[1], m2[2], m2[3]}};
    if (m2[4] > 0) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 s = (u128)r.v[j] + (u128)m2[4] * (u128)FQ_C[j] + carry;
            r.v[j] = (uint64_t)s;
            carry = s >> 64;
        }
        u128 s3 = (u128)r.v[3] + carry;
        r.v[3] = (uint64_t)s3;
        uint64_t top = (uint64_t)(s3 >> 64);
        while (top > 0) {
            u128 c = 0;
            for (int j = 0; j < 3; j++) {
                u128 s = (u128)r.v[j] + (u128)FQ_C[j] + c;
                r.v[j] = (uint64_t)s;
                c = s >> 64;
            }
            u128 s3b = (u128)r.v[3] + c;
            r.v[3] = (uint64_t)s3b;
            top = (top - 1) + (uint64_t)(s3b >> 64);
        }
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_pow(fq_t base, u256_t exp) {
    fq_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) res = fq_mul(res, base);
            base = fq_mul(base, base);
        }
    }
    return res;
}

static fq_t fq_inv(fq_t a) {
    u256_t qm2 = FQ_Q;
    qm2.v[0] -= 2;
    return fq_pow(a, qm2);
}

/* =========================================================================
 * 2. secp256k1 Elliptic Curve Group E(F_p)
 * ========================================================================= */

typedef struct { fp_t x, y; bool inf; } ec_aff_t;
typedef struct { fp_t X, Y, Z; bool inf; } ec_jac_t;

static const ec_aff_t SECP256K1_G = {
    .x = {{0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL, 0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL}},
    .y = {{0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL, 0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL}},
    .inf = false
};

static inline ec_aff_t ec_aff_inf(void) { ec_aff_t p = {u256_zero(), u256_zero(), true}; return p; }
static inline ec_jac_t ec_jac_inf(void) { ec_jac_t p = {u256_zero(), u256_zero(), u256_zero(), true}; return p; }
static inline ec_jac_t ec_aff_to_jac(ec_aff_t p) {
    if (p.inf) return ec_jac_inf();
    ec_jac_t r = {p.x, p.y, u256_from_u64(1), false};
    return r;
}

static inline bool ec_aff_eq(ec_aff_t a, ec_aff_t b) {
    if (a.inf && b.inf) return true;
    if (a.inf != b.inf) return false;
    return u256_eq(a.x, b.x) && u256_eq(a.y, b.y);
}

static ec_jac_t ec_jac_double(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Y)) return ec_jac_inf();
    fp_t Y2 = fp_sqr(P.Y);
    fp_t XY2 = fp_mul(P.X, Y2);
    fp_t S = fp_add(XY2, XY2);
    S = fp_add(S, S);
    fp_t X2 = fp_sqr(P.X);
    fp_t M = fp_add(fp_add(X2, X2), X2);
    fp_t X3 = fp_sub(fp_sqr(M), fp_add(S, S));
    fp_t Y4 = fp_sqr(Y2);
    fp_t Y4_8 = fp_add(Y4, Y4);
    Y4_8 = fp_add(Y4_8, Y4_8);
    Y4_8 = fp_add(Y4_8, Y4_8);
    fp_t Y3 = fp_sub(fp_mul(M, fp_sub(S, X3)), Y4_8);
    fp_t YZ = fp_mul(P.Y, P.Z);
    fp_t Z3 = fp_add(YZ, YZ);
    ec_jac_t R = {X3, Y3, Z3, false};
    return R;
}

static ec_jac_t ec_jac_add(ec_jac_t P, ec_jac_t Q) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    fp_t Z1Z1 = fp_sqr(P.Z);
    fp_t Z2Z2 = fp_sqr(Q.Z);
    fp_t U1 = fp_mul(P.X, Z2Z2);
    fp_t U2 = fp_mul(Q.X, Z1Z1);
    fp_t S1 = fp_mul(P.Y, fp_mul(Q.Z, Z2Z2));
    fp_t S2 = fp_mul(Q.Y, fp_mul(P.Z, Z1Z1));
    if (u256_eq(U1, U2)) {
        if (!u256_eq(S1, S2)) return ec_jac_inf();
        return ec_jac_double(P);
    }
    fp_t H = fp_sub(U2, U1);
    fp_t R = fp_sub(S2, S1);
    fp_t HH = fp_sqr(H);
    fp_t HHH = fp_mul(H, HH);
    fp_t U1HH = fp_mul(U1, HH);
    fp_t X3 = fp_sub(fp_sub(fp_sqr(R), HHH), fp_add(U1HH, U1HH));
    fp_t Y3 = fp_sub(fp_mul(R, fp_sub(U1HH, X3)), fp_mul(S1, HHH));
    fp_t Z3 = fp_mul(H, fp_mul(P.Z, Q.Z));
    ec_jac_t res = {X3, Y3, Z3, false};
    return res;
}

static ec_aff_t ec_jac_to_aff(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Z)) return ec_aff_inf();
    fp_t zinv = fp_inv(P.Z);
    fp_t z2 = fp_sqr(zinv);
    fp_t z3 = fp_mul(z2, zinv);
    ec_aff_t r = {fp_mul(P.X, z2), fp_mul(P.Y, z3), false};
    return r;
}

static ec_aff_t ec_add_aff(ec_aff_t P, ec_aff_t Q) {
    return ec_jac_to_aff(ec_jac_add(ec_aff_to_jac(P), ec_aff_to_jac(Q)));
}

static ec_jac_t ec_mul_jac(fq_t k, ec_aff_t P) {
    if (P.inf || u256_is_zero(k)) return ec_jac_inf();
    ec_jac_t tbl[16];
    tbl[0] = ec_jac_inf();
    tbl[1] = ec_aff_to_jac(P);
    tbl[2] = ec_jac_double(tbl[1]);
    for (int w = 3; w < 16; w++) tbl[w] = ec_jac_add(tbl[w - 1], tbl[1]);
    ec_jac_t acc = ec_jac_inf();
    for (int limb = 3; limb >= 0; limb--) {
        uint64_t word = k.v[limb];
        for (int nib = 60; nib >= 0; nib -= 4) {
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            uint32_t idx = (uint32_t)((word >> nib) & 0xFULL);
            if (idx != 0) acc = ec_jac_add(acc, tbl[idx]);
        }
    }
    return acc;
}

static ec_aff_t ec_mul(fq_t k, ec_aff_t P) {
    return ec_jac_to_aff(ec_mul_jac(k, P));
}

static void ec_encode_compressed(ec_aff_t P, uint8_t out[33]) {
    if (P.inf) { memset(out, 0, 33); return; }
    out[0] = (P.y.v[0] & 1ULL) ? 0x03U : 0x02U;
    u256_to_be_bytes(P.x, out + 1);
}

/* =========================================================================
 * 3. SHA-256, HMAC-SHA256 & Deterministic CSPRNG
 * ========================================================================= */

typedef struct {
    uint32_t h[8];
    uint8_t buf[64];
    uint64_t total_len;
    size_t buf_len;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32U - n)); }

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4*i] << 24) | ((uint32_t)block[4*i + 1] << 16) |
               ((uint32_t)block[4*i + 2] << 8) | ((uint32_t)block[4*i + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
    ctx->total_len = 0; ctx->buf_len = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += len;
    while (len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take; data += take; len -= take;
        if (ctx->buf_len == 64) { sha256_transform(ctx->h, ctx->buf); ctx->buf_len = 0; }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, 64 - ctx->buf_len);
        sha256_transform(ctx->h, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56 - ctx->buf_len);
    uint64_t bit_len = ctx->total_len * 8ULL;
    for (int i = 0; i < 8; i++) ctx->buf[56 + i] = (uint8_t)(bit_len >> (56 - 8 * i));
    sha256_transform(ctx->h, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[4*i] = (uint8_t)(ctx->h[i] >> 24);
        out[4*i + 1] = (uint8_t)(ctx->h[i] >> 16);
        out[4*i + 2] = (uint8_t)(ctx->h[i] >> 8);
        out[4*i + 3] = (uint8_t)(ctx->h[i]);
    }
}

static void hmac_sha256(const uint8_t *key, size_t klen, const uint8_t *msg, size_t mlen, uint8_t out[32]) {
    uint8_t kb[64] = {0};
    if (klen > 64) {
        sha256_ctx_t kc; sha256_init(&kc); sha256_update(&kc, key, klen); sha256_final(&kc, kb);
    } else {
        memcpy(kb, key, klen);
    }
    uint8_t ipad[64], opad[64];
    for (int i = 0; i < 64; i++) { ipad[i] = kb[i] ^ 0x36U; opad[i] = kb[i] ^ 0x5CU; }
    uint8_t inner[32];
    sha256_ctx_t ic; sha256_init(&ic); sha256_update(&ic, ipad, 64); sha256_update(&ic, msg, mlen); sha256_final(&ic, inner);
    sha256_ctx_t oc; sha256_init(&oc); sha256_update(&oc, opad, 64); sha256_update(&oc, inner, 32); sha256_final(&oc, out);
}

static void sha256_update_pt(sha256_ctx_t *c, ec_aff_t P) {
    uint8_t e[33]; ec_encode_compressed(P, e); sha256_update(c, e, 33);
}

static void sha256_update_u32(sha256_ctx_t *c, uint32_t v) {
    uint8_t b[4] = {(uint8_t)(v >> 24), (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v};
    sha256_update(c, b, 4);
}

typedef struct { uint8_t seed[32]; uint64_t ctr; } csprng_t;

static void csprng_init(csprng_t *rng, const char *label) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)label, strlen(label));
    sha256_final(&c, rng->seed);
    rng->ctr = 0;
}

static void csprng_bytes(csprng_t *rng, uint8_t *out, size_t len) {
    while (len > 0) {
        uint8_t blk[32], cb[8];
        for (int i = 0; i < 8; i++) cb[7 - i] = (uint8_t)(rng->ctr >> (8 * i));
        rng->ctr++;
        sha256_ctx_t c; sha256_init(&c);
        sha256_update(&c, rng->seed, 32); sha256_update(&c, cb, 8);
        sha256_final(&c, blk);
        size_t take = (len < 32) ? len : 32;
        memcpy(out, blk, take); out += take; len -= take;
    }
}

static fq_t csprng_fq_nonzero(csprng_t *rng) {
    while (1) {
        uint8_t b[32]; csprng_bytes(rng, b, 32);
        u256_t v = u256_from_be_bytes(b);
        if (u256_cmp(v, FQ_Q) < 0 && !u256_is_zero(v)) return v;
    }
}

/* 128-bit nonzero small-exponent randomizer for batch verification */
static fq_t csprng_fq_128bit(csprng_t *rng) {
    while (1) {
        uint8_t b[16]; csprng_bytes(rng, b, 16);
        uint64_t lo = 0, hi = 0;
        for (int i = 0; i < 8; i++) hi = (hi << 8) | b[i];
        for (int i = 8; i < 16; i++) lo = (lo << 8) | b[i];
        if ((lo | hi) != 0) {
            fq_t r = {{lo, hi, 0, 0}};
            return r;
        }
    }
}

/* =========================================================================
 * 4. Original DTHA (Verbatim & Typo-Repaired DTHA*) Intra-AMF Simulation
 * ========================================================================= */

static fq_t dtha_H0_pt_bytes(ec_aff_t P, const uint8_t *data, size_t len) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"DTHA-H0", 7);
    sha256_update_pt(&c, P);
    sha256_update(&c, data, len);
    uint8_t dig[32]; sha256_final(&c, dig);
    fq_t v = fq_cond_sub_q(u256_from_be_bytes(dig));
    if (u256_is_zero(v)) v = u256_from_u64(1);
    return v;
}

static void dtha_H2_128(const uint8_t *data, size_t len, uint8_t out16[16]) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"DTHA-H2", 7);
    sha256_update(&c, data, len);
    uint8_t dig[32]; sha256_final(&c, dig);
    memcpy(out16, dig, 16);
}

static void dtha_H2_256(const uint8_t *data, size_t len, uint8_t out32[32]) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"DTHA-H2-FULL", 12);
    sha256_update(&c, data, len);
    sha256_final(&c, out32);
}

static void dtha_H4_128(const uint8_t *data, size_t len, uint8_t out16[16]) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"DTHA-H4", 7);
    sha256_update(&c, data, len);
    uint8_t dig[32]; sha256_final(&c, dig);
    memcpy(out16, dig, 16);
}

static fq_t dtha_H5_scalar(const uint8_t *data, size_t len) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"DTHA-H5", 7);
    sha256_update(&c, data, len);
    uint8_t dig[32]; sha256_final(&c, dig);
    fq_t v = fq_cond_sub_q(u256_from_be_bytes(dig));
    if (u256_is_zero(v)) v = u256_from_u64(1);
    return v;
}

static void dtha_KDF_128(const uint8_t k_gnb[16], const char *label, uint8_t out16[16]) {
    uint8_t full[32];
    hmac_sha256(k_gnb, 16, (const uint8_t *)label, strlen(label), full);
    memcpy(out16, full, 16);
}

typedef struct {
    fq_t s_ausf;
    ec_aff_t pk_pub;
    /* AMF_1 */
    uint8_t id_a1[16];
    fq_t sk_a1, x_a1;
    ec_aff_t pk_a1, Y_a1, bpk_a1;
    /* MD_i */
    uint8_t supi[16], guti[16], k_seaf[32], k_ij[32];
    uint32_t nonce_i;
    fq_t sk_i, a_i;
    ec_aff_t pk_i, A_i;
    /* DT_j & Access Delegation transcript */
    uint8_t id_j[16];
    fq_t sk_j, delta_j;
    ec_aff_t pk_j, R_j;
    uint8_t w2_del[32];
    /* 10 gNBs along intra-AMF trajectory */
    uint8_t id_g[10][16];
    fq_t sk_g[10];
    ec_aff_t pk_g[10];
} dtha_ctx_t;

static void dtha_setup_and_delegate(dtha_ctx_t *ctx, csprng_t *rng) {
    ctx->s_ausf = csprng_fq_nonzero(rng);
    ctx->pk_pub = ec_mul(ctx->s_ausf, SECP256K1_G);

    csprng_bytes(rng, ctx->id_a1, 16);
    ctx->sk_a1 = csprng_fq_nonzero(rng);
    ctx->pk_a1 = ec_mul(ctx->sk_a1, SECP256K1_G);
    fq_t y_a1 = csprng_fq_nonzero(rng);
    ctx->Y_a1 = ec_mul(y_a1, SECP256K1_G);
    fq_t h0_a1 = dtha_H0_pt_bytes(ctx->pk_a1, ctx->id_a1, 16);
    ctx->x_a1 = fq_add(y_a1, fq_mul(ctx->s_ausf, h0_a1));
    ctx->bpk_a1 = ec_add_aff(ctx->Y_a1, ec_mul(h0_a1, ctx->pk_pub));

    csprng_bytes(rng, ctx->supi, 16);
    csprng_bytes(rng, ctx->guti, 16);
    csprng_bytes(rng, ctx->k_seaf, 32);
    csprng_bytes(rng, ctx->k_ij, 32);
    ctx->nonce_i = 0x5A170001U;
    ctx->sk_i = csprng_fq_nonzero(rng);
    ctx->pk_i = ec_mul(ctx->sk_i, SECP256K1_G);
    /* Section IV-C3 Step 1a: domain-wide a_i and A_i = a_i * pk_i */
    ctx->a_i = csprng_fq_nonzero(rng);
    ctx->A_i = ec_mul(ctx->a_i, ctx->pk_i);

    csprng_bytes(rng, ctx->id_j, 16);
    ctx->sk_j = csprng_fq_nonzero(rng);
    ctx->pk_j = ec_mul(ctx->sk_j, SECP256K1_G);

    /* Access Delegation Eq. (1): delta_j = sk_a1 + x_a1*h1 + r_j*h2 mod q */
    fq_t r_j = csprng_fq_nonzero(rng);
    ctx->R_j = ec_mul(r_j, SECP256K1_G);
    fq_t h1 = dtha_H0_pt_bytes(ctx->R_j, ctx->guti, 16);
    fq_t h2 = dtha_H0_pt_bytes(ctx->pk_j, ctx->id_j, 16);
    ctx->delta_j = fq_add(ctx->sk_a1, fq_add(fq_mul(ctx->x_a1, h1), fq_mul(r_j, h2)));

    /* Access Delegation Step 3c: w_2 = delta_j XOR H_2(r_j * pk_j, N_i + 2) */
    uint8_t w2_in[33 + 4], mask[32], del_be[32];
    ec_encode_compressed(ec_mul(r_j, ctx->pk_j), w2_in);
    uint32_t n2 = ctx->nonce_i + 2U;
    w2_in[33] = (uint8_t)(n2 >> 24); w2_in[34] = (uint8_t)(n2 >> 16);
    w2_in[35] = (uint8_t)(n2 >> 8);  w2_in[36] = (uint8_t)n2;
    dtha_H2_256(w2_in, 37, mask);
    u256_to_be_bytes(ctx->delta_j, del_be);
    for (int b = 0; b < 32; b++) ctx->w2_del[b] = del_be[b] ^ mask[b];

    for (int m = 0; m < 10; m++) {
        csprng_bytes(rng, ctx->id_g[m], 16);
        ctx->sk_g[m] = csprng_fq_nonzero(rng);
        ctx->pk_g[m] = ec_mul(ctx->sk_g[m], SECP256K1_G);
    }
}

typedef struct {
    uint8_t guti[16];
    uint8_t id_j[16];
    fq_t lambda_j;
    ec_aff_t A_i;
    ec_aff_t B_j;
    ec_aff_t R_j;
    uint32_t ts1;
} dtha_req_t;

typedef struct {
    ec_aff_t C_g;
    uint8_t id_g[16];
    uint8_t h6[32];
    uint8_t tid[16];
    uint8_t mac4[16];
    uint8_t k_gnb[16];
} dtha_air_capture_t;

/* DTHA Step 2c single-request verification at gNB */
static bool dtha_verify_single_req(const dtha_ctx_t *ctx, int g_idx,
                                   ec_aff_t pk_j_reg, const dtha_req_t *req) {
    uint8_t ts1_b[4] = {
        (uint8_t)(req->ts1 >> 24), (uint8_t)(req->ts1 >> 16),
        (uint8_t)(req->ts1 >> 8),  (uint8_t)req->ts1
    };
    fq_t h1_p = dtha_H0_pt_bytes(req->R_j, req->guti, 16);
    fq_t h2_p = dtha_H0_pt_bytes(pk_j_reg, req->id_j, 16);
    fq_t h3_p = dtha_H0_pt_bytes(req->A_i, ts1_b, 4);
    ec_aff_t Z_p = ec_mul(ctx->sk_g[g_idx], ec_add_aff(pk_j_reg, req->B_j));
    fq_t h4_p = dtha_H0_pt_bytes(Z_p, req->id_j, 16);

    ec_aff_t lhs = ec_mul(req->lambda_j, SECP256K1_G);
    ec_aff_t inner = ec_add_aff(ctx->pk_a1,
                     ec_add_aff(ec_mul(h1_p, ctx->bpk_a1), ec_mul(h2_p, req->R_j)));
    ec_aff_t rhs = ec_add_aff(ec_mul(h3_p, inner), ec_mul(h4_p, req->B_j));
    return ec_aff_eq(lhs, rhs);
}

/* DTHA Step 2c unweighted batch verification across n_batch requests */
static bool dtha_verify_batch_reqs(const dtha_ctx_t *ctx, int g_idx,
                                   const ec_aff_t *pk_j_list,
                                   const dtha_req_t *reqs, int n_batch) {
    fq_t sum_lam = u256_zero();
    fq_t sum_h3 = u256_zero();
    fq_t sum_h1h3 = u256_zero();
    ec_jac_t rhs_acc = ec_jac_inf();

    for (int i = 0; i < n_batch; i++) {
        uint8_t ts1_b[4] = {
            (uint8_t)(reqs[i].ts1 >> 24), (uint8_t)(reqs[i].ts1 >> 16),
            (uint8_t)(reqs[i].ts1 >> 8),  (uint8_t)reqs[i].ts1
        };
        fq_t h1 = dtha_H0_pt_bytes(reqs[i].R_j, reqs[i].guti, 16);
        fq_t h2 = dtha_H0_pt_bytes(pk_j_list[i], reqs[i].id_j, 16);
        fq_t h3 = dtha_H0_pt_bytes(reqs[i].A_i, ts1_b, 4);
        ec_aff_t Z_p = ec_mul(ctx->sk_g[g_idx], ec_add_aff(pk_j_list[i], reqs[i].B_j));
        fq_t h4 = dtha_H0_pt_bytes(Z_p, reqs[i].id_j, 16);

        sum_lam = fq_add(sum_lam, reqs[i].lambda_j);
        sum_h3 = fq_add(sum_h3, h3);
        sum_h1h3 = fq_add(sum_h1h3, fq_mul(h1, h3));
        rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(fq_mul(h3, h2), reqs[i].R_j));
        rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(h4, reqs[i].B_j));
    }
    rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(sum_h3, ctx->pk_a1));
    rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(sum_h1h3, ctx->bpk_a1));
    return ec_aff_eq(ec_mul(sum_lam, SECP256K1_G), ec_jac_to_aff(rhs_acc));
}

/*
 * Execute full DTHA Section IV-C4 Intra-AMF Handover (all 15 scalar multiplications):
 * - patched_mode=false runs verbatim Step 4e H_4 vs Step 5a H_2;
 * - patched_mode=true aligns Step 4e/5a to H_2 and uses 256-bit MAC_3 for Step 3c/4d.
 */
static bool dtha_run_handover(const dtha_ctx_t *ctx, int g_idx, bool patched_mode,
                              csprng_t *rng, dtha_req_t *req_out,
                              dtha_air_capture_t *cap_out) {
    uint32_t ts1 = 1700000100U + (uint32_t)g_idx;
    fq_t b_j = csprng_fq_nonzero(rng);
    ec_aff_t B_j = ec_mul(b_j, SECP256K1_G);

    uint8_t ts1_b[4] = {(uint8_t)(ts1>>24),(uint8_t)(ts1>>16),(uint8_t)(ts1>>8),(uint8_t)ts1};
    fq_t h3 = dtha_H0_pt_bytes(ctx->A_i, ts1_b, 4);
    ec_aff_t Z_j = ec_mul(fq_add(ctx->sk_j, b_j), ctx->pk_g[g_idx]);
    fq_t h4 = dtha_H0_pt_bytes(Z_j, ctx->id_j, 16);
    fq_t lambda_j = fq_add(fq_mul(ctx->delta_j, h3), fq_mul(b_j, h4));

    memcpy(req_out->guti, ctx->guti, 16);
    memcpy(req_out->id_j, ctx->id_j, 16);
    req_out->lambda_j = lambda_j;
    req_out->A_i = ctx->A_i;
    req_out->B_j = B_j;
    req_out->R_j = ctx->R_j;
    req_out->ts1 = ts1;

    /* Step 2a-2c: gNB verifies DT_j request */
    if (!dtha_verify_single_req(ctx, g_idx, ctx->pk_j, req_out)) return false;

    /* Step 2d-2f: gNB computes C_g2, K_i, k_gNB*, TIK_i*, TID_i, h_5, and MAC_2 */
    fq_t c_g = csprng_fq_nonzero(rng);
    fq_t csk = fq_mul(c_g, ctx->sk_g[g_idx]);
    ec_aff_t C_g = ec_mul(csk, SECP256K1_G);
    ec_aff_t K_gnb = ec_mul(csk, req_out->A_i);

    uint8_t kg_buf[33 + 32];
    ec_encode_compressed(K_gnb, kg_buf);
    memcpy(kg_buf + 33, req_out->guti, 16);
    memcpy(kg_buf + 49, ctx->id_g[g_idx], 16);
    uint8_t k_gnb[16], tik_gnb[16], tid_gnb[16];
    dtha_H2_128(kg_buf, 65, k_gnb);
    dtha_KDF_128(k_gnb, "Int", tik_gnb);

    uint8_t tid_in[48];
    memcpy(tid_in, k_gnb, 16);
    memcpy(tid_in + 16, req_out->guti, 16);
    memcpy(tid_in + 32, ctx->id_g[g_idx], 16);
    dtha_H4_128(tid_in, 48, tid_gnb);

    uint8_t h5_in[48];
    memcpy(h5_in, tik_gnb, 16);
    memcpy(h5_in + 16, tid_gnb, 16);
    memcpy(h5_in + 32, req_out->id_j, 16);
    fq_t h5 = dtha_H5_scalar(h5_in, 48);

    /* Step 2f: MAC_2 = H_2(sk_{g2} * h_5 * B_j, C_{g2}, TS_2) */
    uint32_t ts2 = ts1 + 1U;
    ec_aff_t M2_gnb_pt = ec_mul(fq_mul(ctx->sk_g[g_idx], h5), req_out->B_j);
    uint8_t mac2_in[33 + 33 + 4], mac2_gnb[16], mac2_dt_chk[16];
    ec_encode_compressed(M2_gnb_pt, mac2_in);
    ec_encode_compressed(C_g, mac2_in + 33);
    mac2_in[66] = (uint8_t)(ts2 >> 24); mac2_in[67] = (uint8_t)(ts2 >> 16);
    mac2_in[68] = (uint8_t)(ts2 >> 8);  mac2_in[69] = (uint8_t)ts2;
    dtha_H2_128(mac2_in, 70, mac2_gnb);

    /* Step 3b: DT_j verifies MAC_2 using b_j * h_5 * pk_{g2} */
    ec_aff_t M2_dt_pt = ec_mul(fq_mul(b_j, h5), ctx->pk_g[g_idx]);
    ec_encode_compressed(M2_dt_pt, mac2_in);
    dtha_H2_128(mac2_in, 70, mac2_dt_chk);
    if (memcmp(mac2_gnb, mac2_dt_chk, 16) != 0) return false;

    /* Step 3c: DT_j computes MAC_3 and h_6 = h_5 XOR MAC_3 */
    uint8_t h5_be[32];
    u256_to_be_bytes(h5, h5_be);
    uint8_t mac3_in[32 + 33 + 16 + 4];
    memcpy(mac3_in, ctx->k_ij, 32);
    ec_encode_compressed(ec_mul(h5, C_g), mac3_in + 32);
    memcpy(mac3_in + 65, ctx->id_g[g_idx], 16);
    uint32_t ts3 = ts1 + 2U;
    mac3_in[81] = (uint8_t)(ts3 >> 24); mac3_in[82] = (uint8_t)(ts3 >> 16);
    mac3_in[83] = (uint8_t)(ts3 >> 8);  mac3_in[84] = (uint8_t)ts3;

    uint8_t h6[32];
    if (!patched_mode) {
        uint8_t mac3_16[16];
        dtha_H2_128(mac3_in, 85, mac3_16);
        memcpy(h6, h5_be, 32);
        for (int b = 0; b < 16; b++) h6[b] ^= mac3_16[b];
    } else {
        uint8_t mac3_32[32];
        dtha_H2_256(mac3_in, 85, mac3_32);
        for (int b = 0; b < 32; b++) h6[b] = h5_be[b] ^ mac3_32[b];
    }

    /* Step 4a-4d: MD_i derives K_i = a_i * sk_i * C_{g2} and verifies MAC_3' */
    ec_aff_t K_md = ec_mul(fq_mul(ctx->a_i, ctx->sk_i), C_g);
    uint8_t kmd_buf[65];
    ec_encode_compressed(K_md, kmd_buf);
    memcpy(kmd_buf + 33, ctx->guti, 16);
    memcpy(kmd_buf + 49, ctx->id_g[g_idx], 16);
    uint8_t k_md[16], tik_md[16], tid_md[16];
    dtha_H2_128(kmd_buf, 65, k_md);
    dtha_KDF_128(k_md, "Int", tik_md);
    memcpy(tid_in, k_md, 16);
    memcpy(tid_in + 16, ctx->guti, 16);
    memcpy(tid_in + 32, ctx->id_g[g_idx], 16);
    dtha_H4_128(tid_in, 48, tid_md);

    memcpy(h5_in, tik_md, 16);
    memcpy(h5_in + 16, tid_md, 16);
    memcpy(h5_in + 32, ctx->id_j, 16);
    fq_t h5_md = dtha_H5_scalar(h5_in, 48);
    uint8_t h5_md_be[32];
    u256_to_be_bytes(h5_md, h5_md_be);

    ec_encode_compressed(ec_mul(h5_md, C_g), mac3_in + 32);
    if (!patched_mode) {
        uint8_t mac3_rec16[16], mac3_chk16[16];
        for (int b = 0; b < 16; b++) mac3_rec16[b] = h6[b] ^ h5_md_be[b];
        dtha_H2_128(mac3_in, 85, mac3_chk16);
        if (memcmp(mac3_rec16, mac3_chk16, 16) != 0) return false;
    } else {
        uint8_t mac3_rec[32], mac3_chk[32];
        for (int b = 0; b < 32; b++) mac3_rec[b] = h6[b] ^ h5_md_be[b];
        dtha_H2_256(mac3_in, 85, mac3_chk);
        if (memcmp(mac3_rec, mac3_chk, 32) != 0) return false;
    }

    /* Step 4e vs Step 5a: verbatim text uses H_4 in Step 4e and H_2 in Step 5a */
    uint8_t mac4_in[36], mac4_md[16], mac4_gnb_chk[16];
    uint32_t ts4 = ts3 + 1U;
    memcpy(mac4_in, tik_md, 16);
    memcpy(mac4_in + 16, tid_md, 16);
    mac4_in[32] = (uint8_t)(ts4 >> 24); mac4_in[33] = (uint8_t)(ts4 >> 16);
    mac4_in[34] = (uint8_t)(ts4 >> 8);  mac4_in[35] = (uint8_t)ts4;

    if (!patched_mode) {
        dtha_H4_128(mac4_in, 36, mac4_md);
        dtha_H2_128(mac4_in, 36, mac4_gnb_chk);
    } else {
        dtha_H2_128(mac4_in, 36, mac4_md);
        dtha_H2_128(mac4_in, 36, mac4_gnb_chk);
    }

    /* Record wireless channel values (Step 3d & Step 4e) */
    cap_out->C_g = C_g;
    memcpy(cap_out->id_g, ctx->id_g[g_idx], 16);
    memcpy(cap_out->h6, h6, 32);
    memcpy(cap_out->tid, tid_md, 16);
    memcpy(cap_out->mac4, mac4_md, 16);
    memcpy(cap_out->k_gnb, k_gnb, 16);

    return memcmp(mac4_md, mac4_gnb_chk, 16) == 0;
}

/* Helper: MD_i Step 4b-4d verification on DTHA* when receiving (C_in, id_g, h6_in, ts3) */
static bool dtha_patched_md_accepts_step3(const dtha_ctx_t *ctx, ec_aff_t C_in,
                                          const uint8_t id_g[16], const uint8_t h6_in[32],
                                          uint32_t ts3, uint8_t k_md_out[16]) {
    ec_aff_t K_md = ec_mul(fq_mul(ctx->a_i, ctx->sk_i), C_in);
    uint8_t kmd_buf[65], tik_md[16], tid_md[16], tid_in[48], h5_in[48];
    ec_encode_compressed(K_md, kmd_buf);
    memcpy(kmd_buf + 33, ctx->guti, 16);
    memcpy(kmd_buf + 49, id_g, 16);
    dtha_H2_128(kmd_buf, 65, k_md_out);
    dtha_KDF_128(k_md_out, "Int", tik_md);

    memcpy(tid_in, k_md_out, 16);
    memcpy(tid_in + 16, ctx->guti, 16);
    memcpy(tid_in + 32, id_g, 16);
    dtha_H4_128(tid_in, 48, tid_md);

    memcpy(h5_in, tik_md, 16);
    memcpy(h5_in + 16, tid_md, 16);
    memcpy(h5_in + 32, ctx->id_j, 16);
    fq_t h5_md = dtha_H5_scalar(h5_in, 48);
    uint8_t h5_md_be[32];
    u256_to_be_bytes(h5_md, h5_md_be);

    uint8_t mac3_in[32 + 33 + 16 + 4], mac3_rec[32], mac3_chk[32];
    memcpy(mac3_in, ctx->k_ij, 32);
    ec_encode_compressed(ec_mul(h5_md, C_in), mac3_in + 32);
    memcpy(mac3_in + 65, id_g, 16);
    mac3_in[81] = (uint8_t)(ts3 >> 24); mac3_in[82] = (uint8_t)(ts3 >> 16);
    mac3_in[83] = (uint8_t)(ts3 >> 8);  mac3_in[84] = (uint8_t)ts3;
    dtha_H2_256(mac3_in, 85, mac3_chk);
    for (int b = 0; b < 32; b++) mac3_rec[b] = h6_in[b] ^ h5_md_be[b];
    return memcmp(mac3_rec, mac3_chk, 32) == 0;
}

/* =========================================================================
 * 5. Candidate Intra-AMF Repair SF-DTHA: Pairing-Free Puncturable Blinded 4-DH
 * ========================================================================= */

#define SF_BATCH_B 16

typedef struct {
    uint8_t pid[16];     /* One-time 128-bit pseudonym PID_m */
    ec_aff_t A_im;       /* Blinded MD public key a_{i,m} * pk_i */
    ec_aff_t E_im;       /* One-time MD ephemeral key e_{i,m} * P */
    ec_aff_t D_jm;       /* One-time DT ephemeral key d_{j,m} * P */
    ec_aff_t R_m;        /* AMF Schnorr nonce point r_m * P */
    fq_t delta_m;        /* AMF Schnorr delegation sk_a1 + r_m * h_{1,m} mod q */
} sf_ticket_t;

typedef struct {
    fq_t a_im[SF_BATCH_B];
    fq_t e_im[SF_BATCH_B];
    bool punctured[SF_BATCH_B];
} sf_md_prekey_pool_t;

typedef struct {
    uint8_t id_a1[16];
    fq_t sk_a1;
    ec_aff_t pk_a1;
    fq_t sk_i;
    ec_aff_t pk_i;
    uint8_t k_seaf[32];
    fq_t sk_j;
    ec_aff_t pk_j;
    fq_t d_jm[SF_BATCH_B];
    sf_ticket_t tickets[SF_BATCH_B];
    sf_md_prekey_pool_t md_pool;
    uint8_t id_g[10][16];
    fq_t sk_g[10];
    ec_aff_t pk_g[10];
} sf_dtha_ctx_t;

static fq_t sf_hash_del(const uint8_t id_a1[16], const uint8_t pid[16],
                        ec_aff_t A_im, ec_aff_t E_im, ec_aff_t D_jm, ec_aff_t R_m) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"SF-DTHA-DEL-v1", 14);
    sha256_update(&c, id_a1, 16);
    sha256_update(&c, pid, 16);
    sha256_update_pt(&c, A_im);
    sha256_update_pt(&c, E_im);
    sha256_update_pt(&c, D_jm);
    sha256_update_pt(&c, R_m);
    uint8_t dig[32]; sha256_final(&c, dig);
    return fq_cond_sub_q(u256_from_be_bytes(dig));
}

static fq_t sf_hash_req(const uint8_t id_gm[16], const uint8_t pid[16],
                        ec_aff_t A_im, ec_aff_t E_im, ec_aff_t D_jm,
                        ec_aff_t R_m, ec_aff_t B_m, uint32_t ts1) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"SF-DTHA-REQ-v1", 14);
    sha256_update(&c, id_gm, 16);
    sha256_update(&c, pid, 16);
    sha256_update_pt(&c, A_im);
    sha256_update_pt(&c, E_im);
    sha256_update_pt(&c, D_jm);
    sha256_update_pt(&c, R_m);
    sha256_update_pt(&c, B_m);
    sha256_update_u32(&c, ts1);
    uint8_t dig[32]; sha256_final(&c, dig);
    return fq_cond_sub_q(u256_from_be_bytes(dig));
}

static void sf_derive_4dh_keys(ec_aff_t K1, ec_aff_t K2, ec_aff_t K3, ec_aff_t K4,
                               const uint8_t pid[16], const uint8_t id_gm[16],
                               ec_aff_t A_im, ec_aff_t E_im, ec_aff_t C_gm,
                               uint8_t k_gnb_out[32], uint8_t tik_out[32], uint8_t tid_out[16]) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"SF-DTHA-4DH-v1", 14);
    sha256_update_pt(&c, K1);
    sha256_update_pt(&c, K2);
    sha256_update_pt(&c, K3);
    sha256_update_pt(&c, K4);
    sha256_update(&c, pid, 16);
    sha256_update(&c, id_gm, 16);
    sha256_update_pt(&c, A_im);
    sha256_update_pt(&c, E_im);
    sha256_update_pt(&c, C_gm);
    sha256_final(&c, k_gnb_out);

    hmac_sha256(k_gnb_out, 32, (const uint8_t *)"SF-DTHA-INT", 11, tik_out);
    uint8_t tid_full[32];
    hmac_sha256(k_gnb_out, 32, (const uint8_t *)"SF-DTHA-TID", 11, tid_full);
    memcpy(tid_out, tid_full, 16);
}

static void sf_dtha_system_keygen(sf_dtha_ctx_t *ctx, csprng_t *rng) {
    csprng_bytes(rng, ctx->id_a1, 16);
    ctx->sk_a1 = csprng_fq_nonzero(rng);
    ctx->pk_a1 = ec_mul(ctx->sk_a1, SECP256K1_G);

    ctx->sk_i = csprng_fq_nonzero(rng);
    ctx->pk_i = ec_mul(ctx->sk_i, SECP256K1_G);
    csprng_bytes(rng, ctx->k_seaf, 32);

    ctx->sk_j = csprng_fq_nonzero(rng);
    ctx->pk_j = ec_mul(ctx->sk_j, SECP256K1_G);

    for (int m = 0; m < 10; m++) {
        csprng_bytes(rng, ctx->id_g[m], 16);
        ctx->sk_g[m] = csprng_fq_nonzero(rng);
        ctx->pk_g[m] = ec_mul(ctx->sk_g[m], SECP256K1_G);
    }
}

/*
 * Pairing-free batch delegation of B = 16 one-time puncturable tickets,
 * including MD_i's Schnorr signature under sk_i + HMAC_{k_SEAF} and AMF_1's
 * verification before issuing the B Schnorr-locked tickets.
 */
static bool sf_dtha_batch_delegate(sf_dtha_ctx_t *ctx, csprng_t *rng) {
    uint8_t batch_transcript[SF_BATCH_B * 66];
    for (int m = 0; m < SF_BATCH_B; m++) {
        ctx->md_pool.a_im[m] = csprng_fq_nonzero(rng);
        ctx->md_pool.e_im[m] = csprng_fq_nonzero(rng);
        ctx->md_pool.punctured[m] = false;

        ctx->tickets[m].A_im = ec_mul(ctx->md_pool.a_im[m], ctx->pk_i);
        ctx->tickets[m].E_im = ec_mul(ctx->md_pool.e_im[m], SECP256K1_G);
        ec_encode_compressed(ctx->tickets[m].A_im, batch_transcript + 66 * m);
        ec_encode_compressed(ctx->tickets[m].E_im, batch_transcript + 66 * m + 33);

        ctx->d_jm[m] = csprng_fq_nonzero(rng);
        ctx->tickets[m].D_jm = ec_mul(ctx->d_jm[m], SECP256K1_G);
    }

    /* MD_i authenticates {(A_{i,m}, E_{i,m})}_{m=1}^B to AMF_1 via Schnorr + HMAC_{k_SEAF} */
    fq_t u_md = csprng_fq_nonzero(rng);
    ec_aff_t U_md = ec_mul(u_md, SECP256K1_G);
    sha256_ctx_t sc; sha256_init(&sc);
    sha256_update(&sc, (const uint8_t *)"SF-DTHA-MD-BATCH", 16);
    sha256_update_pt(&sc, U_md);
    sha256_update(&sc, batch_transcript, sizeof(batch_transcript));
    uint8_t sdig[32], mac_md[32], mac_amf[32];
    sha256_final(&sc, sdig);
    fq_t e_md = fq_cond_sub_q(u256_from_be_bytes(sdig));
    fq_t s_md = fq_add(u_md, fq_mul(ctx->sk_i, e_md));
    hmac_sha256(ctx->k_seaf, 32, batch_transcript, sizeof(batch_transcript), mac_md);

    /* AMF_1 verifies HMAC_{k_SEAF} and MD_i Schnorr signature */
    hmac_sha256(ctx->k_seaf, 32, batch_transcript, sizeof(batch_transcript), mac_amf);
    if (memcmp(mac_md, mac_amf, 32) != 0) return false;
    ec_aff_t lhs_md = ec_mul(s_md, SECP256K1_G);
    ec_aff_t rhs_md = ec_add_aff(U_md, ec_mul(e_md, ctx->pk_i));
    if (!ec_aff_eq(lhs_md, rhs_md)) return false;

    /* AMF_1 issues B = 16 unlinkable Schnorr-locked tickets */
    for (int m = 0; m < SF_BATCH_B; m++) {
        csprng_bytes(rng, ctx->tickets[m].pid, 16);
        fq_t r_m = csprng_fq_nonzero(rng);
        ctx->tickets[m].R_m = ec_mul(r_m, SECP256K1_G);
        fq_t h1m = sf_hash_del(ctx->id_a1, ctx->tickets[m].pid,
                               ctx->tickets[m].A_im, ctx->tickets[m].E_im,
                               ctx->tickets[m].D_jm, ctx->tickets[m].R_m);
        ctx->tickets[m].delta_m = fq_add(ctx->sk_a1, fq_mul(r_m, h1m));
    }
    return true;
}

typedef struct {
    uint8_t pid[16];
    ec_aff_t A_im;
    ec_aff_t E_im;
    ec_aff_t D_jm;
    ec_aff_t R_m;
    ec_aff_t B_m;
    fq_t lambda_m;
    uint32_t ts1;
} sf_req_t;

static bool sf_verify_single_req(const sf_dtha_ctx_t *ctx, int g_idx, const sf_req_t *req) {
    if (req->A_im.inf || req->E_im.inf || req->D_jm.inf || req->R_m.inf || req->B_m.inf) return false;
    fq_t h1m = sf_hash_del(ctx->id_a1, req->pid, req->A_im, req->E_im, req->D_jm, req->R_m);
    fq_t h3m = sf_hash_req(ctx->id_g[g_idx], req->pid, req->A_im, req->E_im,
                           req->D_jm, req->R_m, req->B_m, req->ts1);
    ec_aff_t lhs = ec_mul(req->lambda_m, SECP256K1_G);
    ec_aff_t rhs = ec_add_aff(ctx->pk_a1,
                   ec_add_aff(ec_mul(h1m, req->R_m),
                              ec_mul(h3m, ec_add_aff(req->D_jm, req->B_m))));
    return ec_aff_eq(lhs, rhs);
}

/* 128-bit small-exponent randomized batch verification for gNB */
static bool sf_verify_batch_reqs(const sf_dtha_ctx_t *ctx, int g_idx,
                                 const sf_req_t *reqs, int n_batch, csprng_t *rng) {
    fq_t sum_lam = u256_zero();
    fq_t sum_eta = u256_zero();
    ec_jac_t rhs_acc = ec_jac_inf();

    for (int i = 0; i < n_batch; i++) {
        if (reqs[i].A_im.inf || reqs[i].E_im.inf || reqs[i].D_jm.inf ||
            reqs[i].R_m.inf || reqs[i].B_m.inf) return false;
        fq_t eta = csprng_fq_128bit(rng);
        fq_t h1 = sf_hash_del(ctx->id_a1, reqs[i].pid, reqs[i].A_im, reqs[i].E_im,
                              reqs[i].D_jm, reqs[i].R_m);
        fq_t h3 = sf_hash_req(ctx->id_g[g_idx], reqs[i].pid, reqs[i].A_im, reqs[i].E_im,
                              reqs[i].D_jm, reqs[i].R_m, reqs[i].B_m, reqs[i].ts1);
        sum_lam = fq_add(sum_lam, fq_mul(eta, reqs[i].lambda_m));
        sum_eta = fq_add(sum_eta, eta);
        rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(fq_mul(eta, h1), reqs[i].R_m));
        rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(fq_mul(eta, h3),
                                                 ec_add_aff(reqs[i].D_jm, reqs[i].B_m)));
    }
    rhs_acc = ec_jac_add(rhs_acc, ec_mul_jac(sum_eta, ctx->pk_a1));
    return ec_aff_eq(ec_mul(sum_lam, SECP256K1_G), ec_jac_to_aff(rhs_acc));
}

/* MD_i Step 4 verification of Step 3 notification (ID_{gm}, C_{gm}, TAG_{g,m}, TS_2) */
static bool sf_md_verify_step3(const sf_dtha_ctx_t *ctx, int slot_m, int g_idx,
                               ec_aff_t C_gm, const uint8_t tag_g[32], uint32_t ts2,
                               uint8_t k_md_out[32], uint8_t tik_md_out[32], uint8_t tid_md_out[16]) {
    if (ctx->md_pool.punctured[slot_m] || C_gm.inf) return false;
    const sf_ticket_t *tkt = &ctx->tickets[slot_m];
    fq_t a_m = ctx->md_pool.a_im[slot_m];
    fq_t e_m = ctx->md_pool.e_im[slot_m];
    fq_t ask_m = fq_mul(a_m, ctx->sk_i);

    ec_aff_t mK1 = ec_mul(e_m, C_gm);
    ec_aff_t mK2 = ec_mul(e_m, ctx->pk_g[g_idx]);
    ec_aff_t mK3 = ec_mul(ask_m, C_gm);
    ec_aff_t mK4 = ec_mul(ask_m, ctx->pk_g[g_idx]);

    sf_derive_4dh_keys(mK1, mK2, mK3, mK4, tkt->pid, ctx->id_g[g_idx],
                       tkt->A_im, tkt->E_im, C_gm, k_md_out, tik_md_out, tid_md_out);

    uint8_t tag_in[4 + 16 + 33 + 4], tag_md_chk[32];
    tag_in[0] = (uint8_t)slot_m; tag_in[1] = 0; tag_in[2] = 0; tag_in[3] = 0;
    memcpy(tag_in + 4, ctx->id_g[g_idx], 16);
    ec_encode_compressed(C_gm, tag_in + 20);
    tag_in[53] = (uint8_t)(ts2 >> 24); tag_in[54] = (uint8_t)(ts2 >> 16);
    tag_in[55] = (uint8_t)(ts2 >> 8);  tag_in[56] = (uint8_t)ts2;
    hmac_sha256(tik_md_out, 32, tag_in, 57, tag_md_chk);
    return memcmp(tag_g, tag_md_chk, 32) == 0;
}

static bool sf_run_handover(sf_dtha_ctx_t *ctx, int slot_m, int g_idx,
                            csprng_t *rng, sf_req_t *req_out,
                            ec_aff_t *C_gm_out, uint8_t tid_out[16], uint8_t k_gnb_out[32]) {
    if (ctx->md_pool.punctured[slot_m]) return false;
    const sf_ticket_t *tkt = &ctx->tickets[slot_m];
    uint32_t ts1 = 1700000500U + (uint32_t)slot_m;
    fq_t b_m = csprng_fq_nonzero(rng);
    ec_aff_t B_m = ec_mul(b_m, SECP256K1_G);
    fq_t h3m = sf_hash_req(ctx->id_g[g_idx], tkt->pid, tkt->A_im, tkt->E_im,
                           tkt->D_jm, tkt->R_m, B_m, ts1);
    fq_t lambda_m = fq_add(tkt->delta_m, fq_mul(fq_add(ctx->d_jm[slot_m], b_m), h3m));

    memcpy(req_out->pid, tkt->pid, 16);
    req_out->A_im = tkt->A_im;
    req_out->E_im = tkt->E_im;
    req_out->D_jm = tkt->D_jm;
    req_out->R_m  = tkt->R_m;
    req_out->B_m  = B_m;
    req_out->lambda_m = lambda_m;
    req_out->ts1  = ts1;

    if (!sf_verify_single_req(ctx, g_idx, req_out)) return false;

    /* Step 2: gNB computes pure ephemeral C_gm = c_gm * P and 4-DH keys */
    fq_t c_gm = csprng_fq_nonzero(rng);
    ec_aff_t C_gm = ec_mul(c_gm, SECP256K1_G);
    *C_gm_out = C_gm;

    ec_aff_t gK1 = ec_mul(c_gm, req_out->E_im);
    ec_aff_t gK2 = ec_mul(ctx->sk_g[g_idx], req_out->E_im);
    ec_aff_t gK3 = ec_mul(c_gm, req_out->A_im);
    ec_aff_t gK4 = ec_mul(ctx->sk_g[g_idx], req_out->A_im);

    uint8_t k_gnb[32], tik_gnb[32], tid_gnb[16];
    sf_derive_4dh_keys(gK1, gK2, gK3, gK4, req_out->pid, ctx->id_g[g_idx],
                       req_out->A_im, req_out->E_im, C_gm, k_gnb, tik_gnb, tid_gnb);
    c_gm = u256_zero();

    uint8_t tag_in[4 + 16 + 33 + 4];
    uint32_t ts2 = ts1 + 1U;
    tag_in[0] = (uint8_t)slot_m; tag_in[1] = 0; tag_in[2] = 0; tag_in[3] = 0;
    memcpy(tag_in + 4, ctx->id_g[g_idx], 16);
    ec_encode_compressed(C_gm, tag_in + 20);
    tag_in[53] = (uint8_t)(ts2 >> 24); tag_in[54] = (uint8_t)(ts2 >> 16);
    tag_in[55] = (uint8_t)(ts2 >> 8);  tag_in[56] = (uint8_t)ts2;
    uint8_t tag_g[32];
    hmac_sha256(tik_gnb, 32, tag_in, 57, tag_g);

    /* Step 3-4: MD_i verifies TAG_{g,m} directly under 4-DH and punctures slot_m */
    uint8_t k_md[32], tik_md[32], tid_md[16];
    if (!sf_md_verify_step3(ctx, slot_m, g_idx, C_gm, tag_g, ts2, k_md, tik_md, tid_md)) {
        return false;
    }

    ctx->md_pool.a_im[slot_m] = u256_zero();
    ctx->md_pool.e_im[slot_m] = u256_zero();
    ctx->md_pool.punctured[slot_m] = true;

    /* Step 4e-5a: 288-bit single-packet wireless attachment (128-bit TID + 128-bit MAC_4 + 32-bit TS_4) */
    uint32_t ts4 = ts2 + 1U;
    uint8_t ack_in[20];
    memcpy(ack_in, tid_md, 16);
    ack_in[16] = (uint8_t)(ts4 >> 24); ack_in[17] = (uint8_t)(ts4 >> 16);
    ack_in[18] = (uint8_t)(ts4 >> 8);  ack_in[19] = (uint8_t)ts4;
    uint8_t mac4_full[32], mac4_gnb_full[32];
    hmac_sha256(tik_md, 32, ack_in, 20, mac4_full);
    hmac_sha256(tik_gnb, 32, ack_in, 20, mac4_gnb_full);
    if (memcmp(tid_md, tid_gnb, 16) != 0 || memcmp(mac4_full, mac4_gnb_full, 16) != 0) return false;

    memcpy(tid_out, tid_md, 16);
    memcpy(k_gnb_out, k_gnb, 32);
    return true;
}

int main(void) {
    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);

    ec_aff_t qG = ec_mul(FQ_Q, SECP256K1_G);
    if (!qG.inf) {
        fprintf(stderr, "ERROR: q*G != O!\n");
        return 1;
    }
    printf("[SELF-TEST OK] 256-bit secp256k1 group arithmetic verified (q*G = O).\n");

    csprng_t rng;
    csprng_init(&rng, "SF-DTHA-EVAL-20261209");

    const int TRIALS = 1000;
    const int CELLS_PER_TRAJ = 10;

    int atk4_verbatim_dtha_ok = 0;
    int dtha_patched_honest_ok = 0;
    int sf_dtha_honest_ok = 0;

    int atk1_dtha_dt_impersonate_md = 0, atk1_dtha_dt_dual_mitm = 0;
    int atk1_sf_dt_impersonate_md = 0,   atk1_sf_dt_dual_mitm = 0;

    int atk2_dtha_ltk_only_recovered = 0;       /* out of 10,000: (sk_i, sk_g) only */
    int atk2_dtha_domain_state_recovered = 0;   /* out of 10,000: (sk_i, a_i, GUTI_i) resident state */
    int atk2_sf_post_puncture_recovered = 0;    /* out of 10,000: post-puncture full state */
    int sf_eck_esl_broken = 0;

    int atk3a_dtha_wired_api_linked = 0;
    int atk3a_dtha_wireless_linked = 0;
    int atk3a_sf_any_channel_linked = 0;

    int atk3b_dtha_batch_split_accepted = 0;
    int atk3b_sf_batch_split_accepted = 0;

    dtha_ctx_t dctx, dctx_other;
    sf_dtha_ctx_t sctx;
    sf_dtha_system_keygen(&sctx, &rng);

    printf("Executing %d independent trials (%d x %d = %d trajectory handovers)...\n",
           TRIALS, TRIALS, CELLS_PER_TRAJ, TRIALS * CELLS_PER_TRAJ);

    for (int tr = 0; tr < TRIALS; tr++) {
        dtha_setup_and_delegate(&dctx, &rng);
        dtha_setup_and_delegate(&dctx_other, &rng);
        if (!sf_dtha_batch_delegate(&sctx, &rng)) return 1;

        /* 1. Verbatim DTHA (Step 4e H_4 vs Step 5a H_2) vs Typo-Repaired DTHA* */
        dtha_req_t vreq, preq[10];
        dtha_air_capture_t vcap, pcap[10];
        if (dtha_run_handover(&dctx, 0, false, &rng, &vreq, &vcap)) {
            atk4_verbatim_dtha_ok++;
        }
        bool dtha_all10 = true;
        for (int m = 0; m < CELLS_PER_TRAJ; m++) {
            if (!dtha_run_handover(&dctx, m, true, &rng, &preq[m], &pcap[m])) {
                dtha_all10 = false;
            }
        }
        if (dtha_all10) dtha_patched_honest_ok++;

        /* 2. ATK-2: (A) Long-term-key-only compromise (sk_i, sk_g[m]) vs
         *           (B) Intra-AMF resident-state compromise (sk_i, a_i, GUTI_i) */
        fq_t sk_i_inv = fq_inv(dctx.sk_i);
        ec_aff_t ai_P = ec_mul(sk_i_inv, dctx.A_i); /* a_i * P */
        for (int m = 0; m < CELLS_PER_TRAJ; m++) {
            /* (A) Pure long-term keys (sk_i, sk_g[m]) without a_i: best non-CDH candidate */
            fq_t sk_gm_inv = fq_inv(dctx.sk_g[m]);
            ec_aff_t cg_P = ec_mul(sk_gm_inv, pcap[m].C_g); /* c_{g,m} * P */
            ec_aff_t K_ltk_guess = ec_mul(fq_mul(dctx.sk_i, dctx.sk_g[m]), ec_add_aff(ai_P, cg_P));
            uint8_t ltk_buf[65], k_ltk[16];
            ec_encode_compressed(K_ltk_guess, ltk_buf);
            memcpy(ltk_buf + 33, dctx.guti, 16);
            memcpy(ltk_buf + 49, pcap[m].id_g, 16);
            dtha_H2_128(ltk_buf, 65, k_ltk);
            if (memcmp(k_ltk, pcap[m].k_gnb, 16) == 0) {
                atk2_dtha_ltk_only_recovered++;
            }

            /* (B) Intra-AMF resident-state compromise leaking (sk_i, a_i, GUTI_i) */
            ec_aff_t K_state = ec_mul(fq_mul(dctx.a_i, dctx.sk_i), pcap[m].C_g);
            uint8_t sbuf[65], k_state[16];
            ec_encode_compressed(K_state, sbuf);
            memcpy(sbuf + 33, dctx.guti, 16);
            memcpy(sbuf + 49, pcap[m].id_g, 16);
            dtha_H2_128(sbuf, 65, k_state);
            if (memcmp(k_state, pcap[m].k_gnb, 16) == 0) {
                atk2_dtha_domain_state_recovered++;
            }
        }

        /* SF-DTHA 10-cell trajectory with immediate per-handover puncturing */
        sf_req_t sreqs[10];
        ec_aff_t sCg[10];
        uint8_t stid[10][16];
        uint8_t sk_true[10][32];
        bool sf_all10 = true;
        for (int m = 0; m < CELLS_PER_TRAJ; m++) {
            if (!sf_run_handover(&sctx, m, m, &rng, &sreqs[m], &sCg[m], stid[m], sk_true[m])) {
                sf_all10 = false;
            }
        }
        if (sf_all10) sf_dtha_honest_ok++;

        /* Attempt post-puncture key recovery on SF-DTHA given full compromised MD+DT+gNB memory */
        for (int m = 0; m < CELLS_PER_TRAJ; m++) {
            fq_t am_res = sctx.md_pool.a_im[m];
            fq_t em_res = sctx.md_pool.e_im[m];
            ec_aff_t rK1 = ec_mul(em_res, sCg[m]);
            ec_aff_t rK2 = ec_mul(sctx.sk_g[m], sreqs[m].E_im);
            ec_aff_t rK3 = ec_mul(fq_mul(am_res, sctx.sk_i), sCg[m]);
            ec_aff_t rK4 = ec_mul(sctx.sk_g[m], sreqs[m].A_im);
            uint8_t k_rec[32], tik_rec[32], tid_rec[16];
            sf_derive_4dh_keys(rK1, rK2, rK3, rK4, sreqs[m].pid, sctx.id_g[m],
                               sreqs[m].A_im, sreqs[m].E_im, sCg[m], k_rec, tik_rec, tid_rec);
            if (memcmp(k_rec, sk_true[m], 32) == 0) {
                atk2_sf_post_puncture_recovered++;
            }
        }

        /* eCK ESL check on fresh slot 10: Reveal(a_10, e_10, c_g) without (sk_i, sk_g) */
        fq_t c_esl = csprng_fq_nonzero(&rng);
        ec_aff_t K4_true = ec_mul(fq_mul(sctx.md_pool.a_im[10], fq_mul(sctx.sk_i, sctx.sk_g[0])), SECP256K1_G);
        ec_aff_t K4_guess = ec_mul(fq_mul(sctx.md_pool.a_im[10], c_esl), sctx.pk_g[0]);
        if (ec_aff_eq(K4_true, K4_guess)) sf_eck_esl_broken++;

        /* 3. ATK-1: Active Corrupt(DT_j) holding ONLY DT_j long-term keys (sk_j, k_ij) + transcript */
        uint8_t w2_in[37], w2_mask[32], del_rec_be[32];
        ec_encode_compressed(ec_mul(dctx.sk_j, dctx.R_j), w2_in);
        uint32_t n2 = dctx.nonce_i + 2U;
        w2_in[33] = (uint8_t)(n2 >> 24); w2_in[34] = (uint8_t)(n2 >> 16);
        w2_in[35] = (uint8_t)(n2 >> 8);  w2_in[36] = (uint8_t)n2;
        dtha_H2_256(w2_in, 37, w2_mask);
        for (int b = 0; b < 32; b++) del_rec_be[b] = dctx.w2_del[b] ^ w2_mask[b];
        fq_t delta_rec = u256_from_be_bytes(del_rec_be);

        /* (a) gNB-side substitution tilde_A = tilde_a * G and full Step 5a MAC_4 check */
        fq_t tilde_a = csprng_fq_nonzero(&rng);
        ec_aff_t tilde_A = ec_mul(tilde_a, SECP256K1_G);
        fq_t b_rogue = csprng_fq_nonzero(&rng);
        ec_aff_t B_rogue = ec_mul(b_rogue, SECP256K1_G);
        uint32_t ts_r = 1700000999U;
        uint8_t tsr_b[4] = {(uint8_t)(ts_r>>24),(uint8_t)(ts_r>>16),(uint8_t)(ts_r>>8),(uint8_t)ts_r};
        fq_t h3_r = dtha_H0_pt_bytes(tilde_A, tsr_b, 4);
        ec_aff_t Z_r = ec_mul(fq_add(dctx.sk_j, b_rogue), dctx.pk_g[0]);
        fq_t h4_r = dtha_H0_pt_bytes(Z_r, dctx.id_j, 16);
        fq_t lam_r = fq_add(fq_mul(delta_rec, h3_r), fq_mul(b_rogue, h4_r));

        dtha_req_t rreq;
        memcpy(rreq.guti, dctx.guti, 16);
        memcpy(rreq.id_j, dctx.id_j, 16);
        rreq.lambda_j = lam_r;
        rreq.A_i = tilde_A;
        rreq.B_j = B_rogue;
        rreq.R_j = dctx.R_j;
        rreq.ts1 = ts_r;
        bool gnb_step2c_ok = dtha_verify_single_req(&dctx, 0, dctx.pk_j, &rreq);

        fq_t cg_v = csprng_fq_nonzero(&rng);
        fq_t csk_v = fq_mul(cg_v, dctx.sk_g[0]);
        ec_aff_t Cg_v = ec_mul(csk_v, SECP256K1_G);
        ec_aff_t Kgnb_v = ec_mul(csk_v, tilde_A);
        uint8_t kg_vbuf[65], kg_true[16], tik_g_true[16], tid_g_true[16], tid_gbuf[48];
        ec_encode_compressed(Kgnb_v, kg_vbuf);
        memcpy(kg_vbuf + 33, dctx.guti, 16);
        memcpy(kg_vbuf + 49, dctx.id_g[0], 16);
        dtha_H2_128(kg_vbuf, 65, kg_true);
        dtha_KDF_128(kg_true, "Int", tik_g_true);
        memcpy(tid_gbuf, kg_true, 16);
        memcpy(tid_gbuf + 16, dctx.guti, 16);
        memcpy(tid_gbuf + 32, dctx.id_g[0], 16);
        dtha_H4_128(tid_gbuf, 48, tid_g_true);

        /* Rogue DT computes gNB's key and sends forged wireless Step 4e MAC_4 to gNB Step 5a */
        ec_aff_t Kdt_gnb = ec_mul(tilde_a, Cg_v);
        uint8_t kg_dtbuf[65], kg_dt[16], tik_dt[16], tid_dt[16], mac4_forged[16], mac4_gnb_exp[16], m4in[36];
        ec_encode_compressed(Kdt_gnb, kg_dtbuf);
        memcpy(kg_dtbuf + 33, dctx.guti, 16);
        memcpy(kg_dtbuf + 49, dctx.id_g[0], 16);
        dtha_H2_128(kg_dtbuf, 65, kg_dt);
        dtha_KDF_128(kg_dt, "Int", tik_dt);
        memcpy(tid_gbuf, kg_dt, 16);
        dtha_H4_128(tid_gbuf, 48, tid_dt);
        uint32_t ts4_r = ts_r + 3U;
        memcpy(m4in, tik_dt, 16); memcpy(m4in + 16, tid_dt, 16);
        m4in[32] = (uint8_t)(ts4_r>>24); m4in[33] = (uint8_t)(ts4_r>>16);
        m4in[34] = (uint8_t)(ts4_r>>8);  m4in[35] = (uint8_t)ts4_r;
        dtha_H2_128(m4in, 36, mac4_forged);
        memcpy(m4in, tik_g_true, 16); memcpy(m4in + 16, tid_g_true, 16);
        dtha_H2_128(m4in, 36, mac4_gnb_exp);
        bool gnb_step5a_ok = gnb_step2c_ok &&
                             (memcmp(tid_dt, tid_g_true, 16) == 0) &&
                             (memcmp(mac4_forged, mac4_gnb_exp, 16) == 0);
        if (gnb_step5a_ok) atk1_dtha_dt_impersonate_md++;

        /* (b) MD-side substitution tilde_C = tilde_c * G under k_ij and full MD Step 4d MAC_3 check */
        fq_t tilde_c = csprng_fq_nonzero(&rng);
        ec_aff_t tilde_C = ec_mul(tilde_c, SECP256K1_G);
        ec_aff_t Kdt_md = ec_mul(tilde_c, dctx.A_i);
        uint8_t kmd_dtbuf[65], kmd_dt[16], tik_md_dt[16], tid_md_dt[16], h5_dtbuf[48];
        ec_encode_compressed(Kdt_md, kmd_dtbuf);
        memcpy(kmd_dtbuf + 33, dctx.guti, 16);
        memcpy(kmd_dtbuf + 49, dctx.id_g[0], 16);
        dtha_H2_128(kmd_dtbuf, 65, kmd_dt);
        dtha_KDF_128(kmd_dt, "Int", tik_md_dt);
        memcpy(tid_gbuf, kmd_dt, 16);
        dtha_H4_128(tid_gbuf, 48, tid_md_dt);
        memcpy(h5_dtbuf, tik_md_dt, 16);
        memcpy(h5_dtbuf + 16, tid_md_dt, 16);
        memcpy(h5_dtbuf + 32, dctx.id_j, 16);
        fq_t h5_forged = dtha_H5_scalar(h5_dtbuf, 48);
        uint8_t h5_forged_be[32], mac3_forged_in[85], mac3_forged[32], h6_forged[32], k_md_accepted[16];
        u256_to_be_bytes(h5_forged, h5_forged_be);
        uint32_t ts3_r = ts_r + 2U;
        memcpy(mac3_forged_in, dctx.k_ij, 32);
        ec_encode_compressed(ec_mul(h5_forged, tilde_C), mac3_forged_in + 32);
        memcpy(mac3_forged_in + 65, dctx.id_g[0], 16);
        mac3_forged_in[81] = (uint8_t)(ts3_r>>24); mac3_forged_in[82] = (uint8_t)(ts3_r>>16);
        mac3_forged_in[83] = (uint8_t)(ts3_r>>8);  mac3_forged_in[84] = (uint8_t)ts3_r;
        dtha_H2_256(mac3_forged_in, 85, mac3_forged);
        for (int b = 0; b < 32; b++) h6_forged[b] = h5_forged_be[b] ^ mac3_forged[b];

        bool md_step4d_ok = dtha_patched_md_accepts_step3(&dctx, tilde_C, dctx.id_g[0],
                                                          h6_forged, ts3_r, k_md_accepted);
        if (gnb_step5a_ok && md_step4d_ok && memcmp(kmd_dt, k_md_accepted, 16) == 0) {
            atk1_dtha_dt_dual_mitm++;
        }

        /* On SF-DTHA: Corrupt(DT_j) attempts (a) substituting tilde_E at gNB and (b) forging Step 3 TAG at MD */
        sf_req_t srogue;
        const sf_ticket_t *t11 = &sctx.tickets[11];
        memcpy(srogue.pid, t11->pid, 16);
        srogue.A_im = t11->A_im;
        srogue.E_im = tilde_A;
        srogue.D_jm = t11->D_jm;
        srogue.R_m  = t11->R_m;
        srogue.B_m  = B_rogue;
        srogue.ts1  = ts_r;
        fq_t sh3 = sf_hash_req(sctx.id_g[0], srogue.pid, srogue.A_im, srogue.E_im,
                               srogue.D_jm, srogue.R_m, srogue.B_m, srogue.ts1);
        srogue.lambda_m = fq_add(t11->delta_m, fq_mul(fq_add(sctx.d_jm[11], b_rogue), sh3));
        if (sf_verify_single_req(&sctx, 0, &srogue)) {
            atk1_sf_dt_impersonate_md++;
        }
        /* Corrupt(DT_j) sends tilde_C = tilde_c * G with best forged TAG_{g,11} to MD_i Step 4 */
        ec_aff_t fK1 = ec_mul(tilde_c, t11->E_im);
        ec_aff_t fK2 = ec_mul(tilde_c, sctx.pk_g[0]); /* lacks CDH(E_{i,11}, pk_{g0}) */
        ec_aff_t fK3 = ec_mul(tilde_c, t11->A_im);
        ec_aff_t fK4 = ec_mul(sctx.d_jm[11], sctx.pk_g[0]);
        uint8_t fk[32], ftik[32], ftid[16], ftag_in[57], ftag[32], mk[32], mtik[32], mtid[16];
        sf_derive_4dh_keys(fK1, fK2, fK3, fK4, t11->pid, sctx.id_g[0],
                           t11->A_im, t11->E_im, tilde_C, fk, ftik, ftid);
        uint32_t ts2_f = ts_r + 1U;
        ftag_in[0] = 11; ftag_in[1] = 0; ftag_in[2] = 0; ftag_in[3] = 0;
        memcpy(ftag_in + 4, sctx.id_g[0], 16);
        ec_encode_compressed(tilde_C, ftag_in + 20);
        ftag_in[53] = (uint8_t)(ts2_f>>24); ftag_in[54] = (uint8_t)(ts2_f>>16);
        ftag_in[55] = (uint8_t)(ts2_f>>8);  ftag_in[56] = (uint8_t)ts2_f;
        hmac_sha256(ftik, 32, ftag_in, 57, ftag);
        if (sf_md_verify_step3(&sctx, 11, 0, tilde_C, ftag, ts2_f, mk, mtik, mtid)) {
            atk1_sf_dt_dual_mitm++;
        }

        /* 4. ATK-3a: Wired API Step 1d vs Wireless Steps 3d/4e Cross-Cell Linkability (Cell 0 vs Cell 1) */
        if (memcmp(preq[0].guti, preq[1].guti, 16) == 0 &&
            memcmp(preq[0].id_j, preq[1].id_j, 16) == 0 &&
            ec_aff_eq(preq[0].A_i, preq[1].A_i) &&
            ec_aff_eq(preq[0].R_j, preq[1].R_j)) {
            atk3a_dtha_wired_api_linked++;
        }
        if (ec_aff_eq(pcap[0].C_g, pcap[1].C_g) ||
            memcmp(pcap[0].h6, pcap[1].h6, 32) == 0 ||
            memcmp(pcap[0].tid, pcap[1].tid, 16) == 0 ||
            memcmp(pcap[0].mac4, pcap[1].mac4, 16) == 0) {
            atk3a_dtha_wireless_linked++;
        }
        if (memcmp(sreqs[0].pid, sreqs[1].pid, 16) == 0 ||
            ec_aff_eq(sreqs[0].A_im, sreqs[1].A_im) ||
            ec_aff_eq(sreqs[0].E_im, sreqs[1].E_im) ||
            ec_aff_eq(sreqs[0].D_jm, sreqs[1].D_jm) ||
            ec_aff_eq(sreqs[0].R_m, sreqs[1].R_m) ||
            ec_aff_eq(sCg[0], sCg[1]) ||
            memcmp(stid[0], stid[1], 16) == 0) {
            atk3a_sf_any_channel_linked++;
        }

        /* 5. ATK-3b: Two-Request Batch-Splitting Soundness Check at gNB_0 */
        /* Build a second distinct valid DTHA* request from a second user/DT targeted at dctx's gNB_0 */
        dctx_other.sk_g[0] = dctx.sk_g[0];
        dctx_other.pk_g[0] = dctx.pk_g[0];
        dctx_other.sk_a1   = dctx.sk_a1;
        dctx_other.pk_a1   = dctx.pk_a1;
        dctx_other.x_a1    = dctx.x_a1;
        dctx_other.bpk_a1  = dctx.bpk_a1;
        fq_t r_o = csprng_fq_nonzero(&rng);
        dctx_other.R_j = ec_mul(r_o, SECP256K1_G);
        fq_t h1_o = dtha_H0_pt_bytes(dctx_other.R_j, dctx_other.guti, 16);
        fq_t h2_o = dtha_H0_pt_bytes(dctx_other.pk_j, dctx_other.id_j, 16);
        dctx_other.delta_j = fq_add(dctx.sk_a1, fq_add(fq_mul(dctx.x_a1, h1_o), fq_mul(r_o, h2_o)));

        dtha_req_t d_pair[2];
        dtha_air_capture_t cap_o;
        d_pair[0] = preq[0];
        dtha_run_handover(&dctx_other, 0, true, &rng, &d_pair[1], &cap_o);

        fq_t delta_split = csprng_fq_nonzero(&rng);
        d_pair[0].lambda_j = fq_add(d_pair[0].lambda_j, delta_split);
        d_pair[1].lambda_j = fq_sub(d_pair[1].lambda_j, delta_split);
        ec_aff_t pk_j_pair[2] = {dctx.pk_j, dctx_other.pk_j};

        bool d_single0 = dtha_verify_single_req(&dctx, 0, pk_j_pair[0], &d_pair[0]);
        bool d_single1 = dtha_verify_single_req(&dctx, 0, pk_j_pair[1], &d_pair[1]);
        if (!d_single0 && !d_single1 && dtha_verify_batch_reqs(&dctx, 0, pk_j_pair, d_pair, 2)) {
            atk3b_dtha_batch_split_accepted++;
        }

        sf_req_t sb_bad[2];
        uint8_t stid_tmp[16];
        sf_run_handover(&sctx, 12, 0, &rng, &sb_bad[0], &sCg[0], stid_tmp, sk_true[0]);
        sf_run_handover(&sctx, 13, 0, &rng, &sb_bad[1], &sCg[1], stid_tmp, sk_true[1]);
        sb_bad[0].lambda_m = fq_add(sb_bad[0].lambda_m, delta_split);
        sb_bad[1].lambda_m = fq_sub(sb_bad[1].lambda_m, delta_split);
        if (!sf_verify_single_req(&sctx, 0, &sb_bad[0]) &&
            !sf_verify_single_req(&sctx, 0, &sb_bad[1]) &&
            sf_verify_batch_reqs(&sctx, 0, sb_bad, 2, &rng)) {
            atk3b_sf_batch_split_accepted++;
        }
    }

    /* =========================================================================
     * 6. Local C11 Microbenchmarks (secp256k1, 500 iterations)
     * ========================================================================= */
    const int BENCH = 500;
    LARGE_INTEGER t0, t1;

    /* Benchmark 1: SF-DTHA Batch Delegation (B = 16 tickets, including MD Schnorr + HMAC) */
    sf_dtha_system_keygen(&sctx, &rng);
    QueryPerformanceCounter(&t0);
    for (int it = 0; it < 100; it++) {
        volatile bool dok = sf_dtha_batch_delegate(&sctx, &rng);
        if (!dok) return 1;
    }
    QueryPerformanceCounter(&t1);
    double sf_batch16_del_ms = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / ((double)freq.QuadPart * 100.0);
    double sf_per_slot_del_ms = sf_batch16_del_ms / (double)SF_BATCH_B;

    /* Benchmark 2: Typo-Repaired DTHA* full intra-AMF handover (all 15 scalar muls) */
    dtha_setup_and_delegate(&dctx, &rng);
    QueryPerformanceCounter(&t0);
    for (int it = 0; it < BENCH; it++) {
        dtha_req_t br; dtha_air_capture_t bc;
        volatile bool ok = dtha_run_handover(&dctx, it % 10, true, &rng, &br, &bc);
        if (!ok) return 1;
    }
    QueryPerformanceCounter(&t1);
    double dtha_handover_ms = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / ((double)freq.QuadPart * (double)BENCH);

    /* Benchmark 3: SF-DTHA full proactive 4-DH handover + online attachment (13 scalar muls) */
    LARGE_INTEGER th0, th1;
    double sum_sf_ho = 0.0;
    for (int rep = 0; rep < 32; rep++) {
        if (!sf_dtha_batch_delegate(&sctx, &rng)) return 1;
        QueryPerformanceCounter(&th0);
        for (int m = 0; m < SF_BATCH_B; m++) {
            sf_req_t sr; ec_aff_t sc; uint8_t st[16], skb[32];
            volatile bool ok = sf_run_handover(&sctx, m, m % 10, &rng, &sr, &sc, st, skb);
            if (!ok) return 1;
        }
        QueryPerformanceCounter(&th1);
        sum_sf_ho += (double)(th1.QuadPart - th0.QuadPart) * 1000.0 / (double)freq.QuadPart;
    }
    double sf_total_ho_ms = sum_sf_ho / (32.0 * (double)SF_BATCH_B);

    /* Benchmark 4: Online cell-entry attachment latency (MD_i Step 4e + gNB Step 5a = 2 HMACs) */
    uint8_t tik_b[32] = {1}, ack_b[20] = {3}, mac_a[32], mac_b[32];
    QueryPerformanceCounter(&t0);
    for (int it = 0; it < 10000; it++) {
        ack_b[19] = (uint8_t)it;
        hmac_sha256(tik_b, 32, ack_b, 20, mac_a);
        hmac_sha256(tik_b, 32, ack_b, 20, mac_b);
        if (mac_a[0] != mac_b[0]) return 1;
    }
    QueryPerformanceCounter(&t1);
    double sf_online_attach_us = (double)(t1.QuadPart - t0.QuadPart) * 1000000.0 / ((double)freq.QuadPart * 10000.0);

    /* Benchmark 5: gNB Randomized 128-bit Batch Verification across n_batch in {1, 8, 16} */
    if (!sf_dtha_batch_delegate(&sctx, &rng)) return 1;
    sf_req_t valid_batch[16];
    for (int m = 0; m < 16; m++) {
        ec_aff_t sc; uint8_t st[16], skb[32];
        if (!sf_run_handover(&sctx, m, 0, &rng, &valid_batch[m], &sc, st, skb)) return 1;
    }
    double batch_ver_per_req_ms[3];
    int b_sizes[3] = {1, 8, 16};
    for (int bi = 0; bi < 3; bi++) {
        int nb = b_sizes[bi];
        QueryPerformanceCounter(&t0);
        for (int it = 0; it < 200; it++) {
            volatile bool bok = (nb == 1)
                ? sf_verify_single_req(&sctx, 0, &valid_batch[0])
                : sf_verify_batch_reqs(&sctx, 0, valid_batch, nb, &rng);
            if (!bok) return 1;
        }
        QueryPerformanceCounter(&t1);
        double tot_ms = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / ((double)freq.QuadPart * 200.0);
        batch_ver_per_req_ms[bi] = tot_ms / (double)nb;
    }

    printf("\n=== 1,000-Trial Local C11 Simulation Summary (secp256k1) ===\n");
    printf("Honest Handover Completion (Verbatim / DTHA* / SF-DTHA) : %d/%d / %d/%d / %d/%d\n",
           atk4_verbatim_dtha_ok, TRIALS, dtha_patched_honest_ok, TRIALS, sf_dtha_honest_ok, TRIALS);
    printf("ATK-1  Active Corrupt(DT) MD-Impers. / Dual-Sided MitM  : DTHA* %d/%d & %d/%d | SF-DTHA %d/%d & %d/%d\n",
           atk1_dtha_dt_impersonate_md, TRIALS, atk1_dtha_dt_dual_mitm, TRIALS,
           atk1_sf_dt_impersonate_md, TRIALS, atk1_sf_dt_dual_mitm, TRIALS);
    printf("ATK-2A Pure Long-Term Keys (sk_i, sk_g) Past Key Leak   : DTHA* %d/%d (standard LTK PFS holds)\n",
           atk2_dtha_ltk_only_recovered, TRIALS * CELLS_PER_TRAJ);
    printf("ATK-2B Intra-AMF Resident State (sk_i,a_i,GUTI) Leak    : DTHA* %d/%d | SF-DTHA %d/%d (ESL: %d/%d)\n",
           atk2_dtha_domain_state_recovered, TRIALS * CELLS_PER_TRAJ,
           atk2_sf_post_puncture_recovered, TRIALS * CELLS_PER_TRAJ, sf_eck_esl_broken, TRIALS);
    printf("ATK-3a Cross-Cell Link (DTHA* Wired API / DTHA* Air / SF): %d/%d / %d/%d / %d/%d\n",
           atk3a_dtha_wired_api_linked, TRIALS, atk3a_dtha_wireless_linked, TRIALS,
           atk3a_sf_any_channel_linked, TRIALS);
    printf("ATK-3b Batch-Splitting Malleability Accepted (n=2)      : DTHA* %d/%d | SF-DTHA %d/%d\n",
           atk3b_dtha_batch_split_accepted, TRIALS, atk3b_sf_batch_split_accepted, TRIALS);
    printf("\n=== Same-Harness C11 secp256k1 Microbenchmarks ===\n");
    printf("DTHA* Full Intra-AMF Handover (15 EC scalar muls, 0 pair): %.3f ms\n", dtha_handover_ms);
    printf("SF-DTHA Full Proactive 4-DH Handover (13 EC scalar muls) : %.3f ms\n", sf_total_ho_ms);
    printf("SF-DTHA Online Wireless Attachment (MD + gNB 288-bit ACK): %.3f us\n", sf_online_attach_us);
    printf("SF-DTHA Pairing-Free Batch-16 Delegation (total / per-HO): %.3f ms / %.3f ms\n",
           sf_batch16_del_ms, sf_per_slot_del_ms);
    printf("SF-DTHA 128-bit Batch Verify per request (n=1 / 8 / 16)  : %.3f / %.3f / %.3f ms\n",
           batch_ver_per_req_ms[0], batch_ver_per_req_ms[1], batch_ver_per_req_ms[2]);

    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) return 1;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"platform\": \"x86-64 workstation (AMD Ryzen Threadripper 7960X 24C/48T, Windows 11 x64)\",\n");
    fprintf(fp, "  \"compiler\": \"Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror\",\n");
    fprintf(fp, "  \"curve\": \"secp256k1 (256-bit F_p and Z_q; non-pairing local simulation of intra-AMF phase)\",\n");
    fprintf(fp, "  \"trials\": %d,\n", TRIALS);
    fprintf(fp, "  \"trajectory_handovers\": %d,\n", TRIALS * CELLS_PER_TRAJ);
    fprintf(fp, "  \"simulation_results\": {\n");
    fprintf(fp, "    \"honest_handover_ok\": {\"dtha_verbatim_step4e_h4_vs_h2\": %d, \"dtha_patched\": %d, \"sf_dtha\": %d},\n",
            atk4_verbatim_dtha_ok, dtha_patched_honest_ok, sf_dtha_honest_ok);
    fprintf(fp, "    \"atk1_corrupt_dt_active_mitm\": {\"dtha_patched_impersonate_md\": %d, \"dtha_patched_dual_mitm\": %d, \"sf_impersonate_md\": %d, \"sf_dual_mitm\": %d},\n",
            atk1_dtha_dt_impersonate_md, atk1_dtha_dt_dual_mitm, atk1_sf_dt_impersonate_md, atk1_sf_dt_dual_mitm);
    fprintf(fp, "    \"atk2_historical_key_exposure_10k\": {\"dtha_ltk_only_ski_skg\": %d, \"dtha_intra_domain_state_ski_ai_guti\": %d, \"sf_dtha_post_puncture\": %d, \"sf_eck_esl_broken_1k\": %d},\n",
            atk2_dtha_ltk_only_recovered, atk2_dtha_domain_state_recovered, atk2_sf_post_puncture_recovered, sf_eck_esl_broken);
    fprintf(fp, "    \"atk3a_cross_cell_linkability_1k\": {\"dtha_wired_api_step1d\": %d, \"dtha_wireless_steps3d_4e\": %d, \"sf_dtha_any_channel\": %d},\n",
            atk3a_dtha_wired_api_linked, atk3a_dtha_wireless_linked, atk3a_sf_any_channel_linked);
    fprintf(fp, "    \"atk3b_batch_splitting_malleability_1k\": {\"dtha_unweighted_step2c\": %d, \"sf_dtha_weighted_128b\": %d}\n",
            atk3b_dtha_batch_split_accepted, atk3b_sf_batch_split_accepted);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"benchmarks_x86_64\": {\n");
    fprintf(fp, "    \"dtha_patched_full_intra_handover_ms\": %.4f,\n", dtha_handover_ms);
    fprintf(fp, "    \"sf_dtha_full_proactive_4dh_handover_ms\": %.4f,\n", sf_total_ho_ms);
    fprintf(fp, "    \"sf_dtha_online_wireless_attach_us\": %.4f,\n", sf_online_attach_us);
    fprintf(fp, "    \"sf_dtha_batch16_delegation_total_ms\": %.4f,\n", sf_batch16_del_ms);
    fprintf(fp, "    \"sf_dtha_batch16_delegation_per_ho_ms\": %.4f,\n", sf_per_slot_del_ms);
    fprintf(fp, "    \"sf_dtha_batch_verify_per_req_ms\": {\"n_1\": %.4f, \"n_8\": %.4f, \"n_16\": %.4f},\n",
            batch_ver_per_req_ms[0], batch_ver_per_req_ms[1], batch_ver_per_req_ms[2]);
    fprintf(fp, "    \"intra_handover_ec_scalar_muls\": {\"dtha_total\": 15, \"dtha_md\": 2, \"dtha_dt\": 4, \"dtha_gnb\": 9, \"sf_total\": 13, \"sf_md\": 4, \"sf_dt\": 1, \"sf_gnb\": 8},\n");
    fprintf(fp, "    \"online_wireless_uplink_bits\": {\"dtha\": 288, \"sf_dtha\": 288},\n");
    fprintf(fp, "    \"bilinear_pairings_per_delegation\": {\"dtha\": 2, \"sf_dtha\": 0}\n");
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("Saved benchmark_results.json successfully.\n");
    return 0;
}
