# [Preliminary Work] A Preliminary Analysis of DTHA: Potential Issues and a Candidate Repair

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The observations, candidate design, and benchmark figures below are preliminary; our C11 benchmarks run a local `secp256k1` reimplementation of the intra-AMF phase rather than official C/C++ reference code, and the Lean 4.31.0 files check simplified finite-field and free-term lemmas rather than full interactive protocol execution. Corrections and feedback from the original authors and the community are welcome.

> [!NOTE]
> **`"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: Everything in this repository ([`paper/main.pdf`](paper/main.pdf), [`experiments/sf_dtha_eval.c`](experiments/sf_dtha_eval.c), and [`VerifiedSFDTHA/`](VerifiedSFDTHA/)) is provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic discussion and verification.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for the **DTHA** scheme (*"DTHA: A Digital Twin-Assisted Handover Authentication Scheme for 5G and Beyond"*, `arXiv:2506.11669v1`, and official ProVerif repository `GuanjieLi/DTHA`) belong exclusively to its original authors (**Guanjie Li, Tom H. Luan, Chengzhe Lai, Jinkai Zheng, and Rongxing Lu**).

---

## Overview

Li et al. (`arXiv:2506.11669v1`) proposed **DTHA**, a proactive 5G handover authentication scheme in which an operator-hosted digital twin (`DT_j`) pre-exchanges handover parameters with upcoming base stations (`gNB`s) over a wired API so the mobile device (`MD_i`) attaches over the air with a single `288`-bit acknowledgment. In Section VI-F of `arXiv:2506.11669v1`, the original authors also candidly note that cloud digital twins face denial-of-service, side-channel, and interface risks and recommend periodic rotation of the long-term MD–DT key `k_{ij}` together with server hardening.

This repository archives a second-reviewed preliminary analysis of the DTHA specification, security arguments, and official `DTHA.pv` ProVerif script, along with a candidate pairing-free intra-AMF construction (**`SF-DTHA`**) evaluated in a local `secp256k1` C11 simulation and `28` supporting Lean 4.31.0 algebraic lemmas.

---

## Summary of Findings After Second Review

| Claim | Status after second review | True scope |
| :--- | :--- | :--- |
| **`ATK-1`** (Compromised-twin active key substitution) | **`CONFIRMED`** | Section III-B of `arXiv:2506.11669v1` permits compromise of `DT_j`'s long-term secrets `(sk_j, k_{ij})`, whereas Theorem 1's `Corrupt` oracle omits `DT_j` and BAN logic assumes `DT_j` jurisdiction. From `(sk_j, k_{ij})` and the delegation transcript, an adversary recovers `(A_i, \delta_j, GUTI_i)`. Because Equation (1)'s `\delta_j` does not bind `A_i` or `pk_i` (and `gNB_2` does not store `pk_i`) while `MD_i` checks `C_{g2}` solely under `k_{ij}`, an active compromised `DT_j` can substitute `\tilde{A}_i = \tilde{a} P` toward `gNB_2` and `\tilde{C}_{g2} = \tilde{c} P` toward `MD_i` (`1000/1000` in our local C11 simulation of typo-repaired `DTHA*`). Section V-D2's passive argument holds for an honest-but-curious twin, and Section VI-F's qualitative DT threat discussion is credited. |
| **`ATK-2`** (Intra-AMF `a_i` reuse vs. forward secrecy) | **`OVERSTATED` (narrowed)** | Under standard Perfect Forward Secrecy — compromise of long-term private keys `(sk_i, sk_g)` alone, as defined in Section III-C and Theorem 1 `Game_3` — DTHA **retains forward secrecy** (`0/10000` keys exposed) because each `gNB` samples a fresh `c_g` per handover (`CDH(a_i P, c_g P)`). However, Section V-D5 assumes per-session `a_i`, whereas Section IV-C3 Step 1a selects one `a_i` across multiple intra-AMF handovers. Prior same-domain keys are exposed specifically when `MD_i`'s active resident domain state `(sk_i, a_i, GUTI_i)` leaks while `MD_i` remains in that domain (`10000/10000`), or under CK/eCK cross-session `Reveal` of a later same-domain session's `a_i` plus `Corrupt(MD_i)`. |
| **`ATK-3a`** (Cross-cell identifier linkability) | **`OVERSTATED` (narrowed)** | Step 1d sends static `(GUTI_i, ID_j, A_i, R_j)` across target `gNB`s over the wired DT–gNB API (`1000/1000` wired/gNB correlation, and on `public_wireless_channel` in `DTHA.pv` line 92). However, Section III-C and Section V-D3 explicitly scope unlinkability to **wireless-channel eavesdropping**; wireless Steps 3d and 4e omit those four fields and refresh `(C_{g2}, h_6, TID_i, MAC_4)` on every handover (`0/1000` wireless field collisions). |
| **`ATK-3b`** (Unweighted Step 2c batch verification) | **`OVERSTATED` (narrowed)** | Step 2c's batch equation `\sum_{j=1}^n \lambda_j P` omits small-exponent randomizers, so shifting two valid signature scalars to `(\lambda_1 + \Delta, \lambda_2 - \Delta) \bmod q` (`\Delta \neq 0`) produces two individually invalid signatures that pass batch verification (`1000/1000`). Because `h'_{3j} = H_0(A'_{ij}, TS'_{1j})` multiplies `pk_{a1}`, `n = 2` splitting does not let an unprivileged external attacker inject an unauthorized `\tilde{A}_i`; it is a batch-verification soundness and signature-malleability defect. |
| **`ATK-3c`** (Step 3c `h_6 = h_5 \oplus MAC_3` bit width) | **`OVERSTATED` (narrowed)** | Section IV-C1 defines `H_5 \to \mathbb{Z}_q^*` (`256` bits) and `H_2 \to \{0,1\}^{128}`, whereas Section VI-D's `544`-bit Step 3d budget implicitly assumes `128`-bit `h_6`. Because `h_5 = H_5(TIK_i^*, TID_i, ID_j)` is a one-way hash already transmitted in cleartext in Step 2g, this specification width mismatch does not expose `TIK_i^*` or `k_{gNB}^*`. |
| **`ATK-4`** (Steps 4b, 4e, and 5a notation slips) | **`OVERSTATED` (narrowed)** | In `arXiv:2506.11669v1`, Step 4b writes `x_i` instead of `sk_i`, and Step 4e computes `MAC_4` with `H_4` while Step 5a checks `H_2` (causing literal domain-separated code to reject Step 5a until aligned to `DTHA*`). These are editorial manuscript typos absent in `DTHA.pv` lines 60, 75, and 133 (which use `sk_i` and consistent `H6`). |
| **`ATK-5`** (Unreachable events in official `DTHA.pv`) | **`CONFIRMED`** | Across all `162` lines of `DTHA.pv`, every process blocks before reaching any queried event or secret output in both honest and Dolev–Yao attacker traces: `gNB` blocks unconditionally at line 117 (`con1(h3,h4)` vs. nested `con1(con1(xh1,xh2),con1(xh3,xh4))` with unexported `pk_j`), line 145 sets `A = point_mul(pk_a,a)` with no DH equational theory, `DT` blocks at lines 94–98 (`4`-tuple vs. `5`-tuple and `xC_g` vs. `pk_g`), and `V` blocks at lines 66–71 (`con2` vs. `con5`/`con6`, `H7` vs. `H1`, uninvertible `oplus(h_5,xh_6)`, and `3`-tuple `termV` vs. `7`-tuple `acceptsgNB`). Consequently, all five ProVerif queries in Fig. 5(b) hold vacuously. |

---

## Scope of the Local C11 Simulation (`experiments/sf_dtha_eval.c`)

Because the original paper provides analytical latency formulas and `DTHA.pv` rather than a C/C++ implementation, [`experiments/sf_dtha_eval.c`](experiments/sf_dtha_eval.c) is **our own local C11 simulation** (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on an AMD Ryzen Threadripper 7960X workstation) over non-pairing 256-bit `secp256k1`, SHA-256, and HMAC-SHA256:

- **Group / Pairing Simplification**: Because `secp256k1` has no bilinear pairing, our simulation models all `15` elliptic-curve scalar multiplications of DTHA's pairing-free intra-AMF handover phase (`2` on `MD_i`, `4` on `DT_j`, `9` on `gNB_2`, including Step 2f/3b `MAC_2`) after pre-computing Equation (1)'s `\delta_j`, omitting the two bilinear pairings executed once per domain during DTHA's Access Delegation phase.
- **Candidate Intra-AMF Design (`SF-DTHA`) & Trade-offs**: `SF-DTHA` replaces pairing-based delegation with `B = 16` Schnorr-locked one-time blinded 4-DH prekey tickets `(A_{i,m} = a_{i,m} pk_i, E_{i,m} = e_{i,m} P)`, authenticates `gNB_m`'s `C_{gm}` directly to `MD_i` via `K_2 = CDH(E_{i,m}, pk_{gm})`, zeroizes `(a_{i,m}, e_{i,m}) <- (0, 0)` immediately upon Step 4 verification, and applies `128`-bit small-exponent batch weights `\eta_\ell`. As trade-offs, `SF-DTHA` increases `MD_i`'s pre-handover computation from `2` to `4` scalar multiplications (still prior to cell entry, keeping online attachment at `288` bits / `2` HMACs), uses a `256`-bit Step 3 notification tag, and addresses intra-AMF handovers only.

| Local `secp256k1` C11 Metric (`1,000` Trials / `10,000` Intra-AMF Handovers) | `DTHA` / `DTHA*` | Candidate `SF-DTHA` |
| :--- | :---: | :---: |
| Honest Intra-AMF Handover Completion | `0 / 1000` verbatim; `1000 / 1000` `DTHA*` | `1000 / 1000` |
| `ATK-1` Active `Corrupt(DT)` Impersonation & Dual-Sided Substitution | `1000 / 1000` (`DTHA*`) | `0 / 1000` |
| `ATK-2A` Pure Long-Term-Key `(sk_i, sk_g)` Compromise (`10,000` HOs) | `0 / 10000` (PFS holds) | `0 / 10000` |
| `ATK-2B` Active Intra-Domain State `(sk_i, a_i, GUTI_i)` Leak (`10,000` HOs) | `10000 / 10000` | `0 / 10000` (zeroized) |
| `ATK-3a` Cross-Cell Field Match (Wired API Step 1d / Wireless Steps 3d–4e) | `1000 / 1000` / `0 / 1000` | `0 / 1000` / `0 / 1000` |
| `ATK-3b` Two-Request Batch-Splitting Malleability (`n = 2`) | `1000 / 1000` accepted | `0 / 1000` (`128`-bit `\eta_\ell`) |
| Same-Harness Full Intra-AMF Handover Latency (`15` vs. `13` EC scalar muls) | `0.951 ms` | `0.842 ms` |
| Pairing-Free Batch-16 Delegation (`total` / `amortized per HO`) | `2` pairings / domain (not timed on `secp256k1`) | `4.156 ms` / `0.260 ms` (`0` pairings) |
| `gNB` Verification per Request (`Single` / `Batch-8` / `Batch-16`) & Air ACK | Unweighted / `288 bits` | `0.184` / `0.131` / `0.125 ms` & `1.91 us` (`288 bits`) |

---

## Exact Scope of the Lean 4.31.0 Files (`VerifiedSFDTHA/`)

The five Lean 4.31.0 modules under [`VerifiedSFDTHA/`](VerifiedSFDTHA/) compile `28` zero-`sorry` theorems under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit ([`VerifiedSFDTHA/Audit/Axioms.lean`](VerifiedSFDTHA/Audit/Axioms.lean)) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Important Scope Clarification**: These Lean modules do **not** mechanize computational CDH/ROM reductions or full interactive protocol trace verification. They verify simplified algebraic and symbolic properties over `ZMod q`, finite records, and inductive free terms:

- `ATK1RogueTwinMitMAnd4DHRepair.lean` (`T1`–`T6`): Commutative exponent identities over `ZMod q`, linear Step 2c acceptance for arbitrary `\tilde{a}` when `\delta_j` omits `A_i`, two-transcript Schnorr witness extraction over prime `ZMod q`, and `K_2` inequality `\tilde{c} \cdot e_{i,m} \neq e_{i,m} \cdot sk_{gm}` when `e_{i,m} \neq 0` and `\tilde{c} \neq sk_{gm}`.
- `ATK2RetroactivePFSAndPuncturablePool.lean` (`T7`–`T12`): Exponent equality `(a_i * sk_i) * (c_g * sk_g) = (c_g * sk_g) * (a_i * sk_i)` when both `a_i` and `sk_i` are leaked (`T7`), finite record-slot zeroization invariants (`T8`–`T9`), and `Function.Bijective` proofs for nonzero scalar multiplication `x |-> x * c` on prime `ZMod q` (`T10`–`T12`).
- `ATK3TrackingAndBatchSplittingRepair.lean` (`T13`–`T17`): Constant projection equality across cell indices (`T13`), additive cancellation `(\lambda_1 + \Delta) + (\lambda_2 - \Delta) = \lambda_1 + \lambda_2` vs. weighted detection `(\eta_1 - \eta_2)\Delta \neq 0` (`T14`, `T17`), `Nat.xor_zero` on a two-word pair (`T15`), and scalar blinding bijectivity (`T16`).
- `ATK4CompletenessAndATK5ProVerifVacuity.lean` (`T18`–`T23`): Boolean check `(H4 x == H2 x) = false` when `H4 x != H2 x` (`T18`), inductive `PVTerm.con1` depth non-unification (`T19`), ignored key parameters in `pvCheckSign1` (`T20`), list-length inequality `3 != 7` (`T21`), and propositional vacuous implication `\neg P -> (P -> Q)` (`T22`).
- `SFDTHAProtocolComplete.lean` (`T24`–`T28`): Linear Schnorr and `n`-sum weighted batch identities over `ZMod q` (`T24`–`T25`), integer constants `128 + 128 + 32 = 288` (`T26`), and a real-number triangle inequality `|p_0 - 1/2| <= ...` assuming abstract game-hop bounds as hypotheses (`T27`–`T28`).

*Note on Historical Identifiers*: The `.lean` source files are kept unchanged from the initial December 2026 commit to preserve deterministic build and CI compatibility; historical theorem names (`T7`, `T13`–`T15`, `T18`) should be read under the narrowed protocol scopes documented in the table above.

---

## Revision Note (December 2026 Second Review)

Relative to the initial December 2026 public draft, this repository was revised after an internal second review:

1. **Claim Calibration**: `ATK-2` was narrowed from a general PFS failure to intra-AMF resident-state / cross-session `a_i` reuse after explicitly verifying that pure long-term-key PFS under `(sk_i, sk_g)` holds (`0/10000`). `ATK-3a` was narrowed to wired DT–gNB API linkability after confirming `0/1000` wireless-channel collisions under Section III-C's wireless unlinkability definition. `ATK-3b` was narrowed to an unweighted batch-soundness defect, and `ATK-3c` and `ATK-4` were reclassified as specification bit-width and manuscript notation slips.
2. **Tone & Fair Credit**: Sensational language was removed, the manuscript was neutrally retitled, and explicit credit was added for Li et al.'s Section VI-F discussion of DT server risks and periodic `k_{ij}` updates.
3. **C11 Benchmark Fixes**: Missing Step 2f/3b `MAC_2` operations (`2` scalar multiplications) were added to `DTHA*`; system key generation was separated from `SF-DTHA` batch-16 delegation (adding `MD_i` Schnorr and `HMAC_{k_SEAF}` verification); full end-to-end MAC and two-request Step 2c batch checks were implemented; artificial C11 loop counters for static `DTHA.pv` and bit-width properties and an invalid hash-bit coin distinguisher were removed; and cross-machine pairing timing comparisons were replaced by exact operation counts.
4. **Citation & Scope Fixes**: A citation to a commented-out LaTeX source line and a subsection numbering slip (Section V-D5 vs. V-D6) were corrected, bibliographic metadata in `refs.bib` was verified, and the exact scope of both the local `secp256k1` C11 simulation and the `28` Lean 4.31.0 algebraic lemmas was documented explicitly.

---

## Repository Structure

```text
verified-sf-dtha/
├── VerifiedSFDTHA.lean                                     # Root Lean 4.31.0 library import
├── VerifiedSFDTHA/
│   ├── ATK1RogueTwinMitMAnd4DHRepair.lean                  # T1-T6: ZMod q key-substitution & 4-DH / Schnorr lemmas
│   ├── ATK2RetroactivePFSAndPuncturablePool.lean           # T7-T12: ZMod q slot-zeroization & multiplication bijections
│   ├── ATK3TrackingAndBatchSplittingRepair.lean            # T13-T17: Header projection, batch sum & blinding lemmas
│   ├── ATK4CompletenessAndATK5ProVerifVacuity.lean         # T18-T23: Free-term non-unification & vacuous implication
│   ├── SFDTHAProtocolComplete.lean                         # T24-T28: Weighted batch linearity, bit budget & triangle bound
│   └── Audit/Axioms.lean                                   # #print axioms zero-sorry audit across all 28 theorems
├── paper/
│   ├── main.pdf                                            # 5-page IEEEtran preliminary analysis manuscript
│   ├── main.tex                                            # IEEEtran LaTeX source
│   ├── refs.bib                                            # Verified bibliography
│   └── figures/fig_dtha_evaluation.pdf                     # 3-panel local C11 secp256k1 simulation figure
└── experiments/
    ├── sf_dtha_eval.c                                      # Standalone C11 256-bit secp256k1 simulation & benchmark
    ├── build_c11.bat                                       # Portable Clang C11 build & run script
    ├── benchmark_results.json                              # Raw JSON output from 1,000-trial local simulation
    └── plot_dtha_figures.py                                # Figure generator
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
