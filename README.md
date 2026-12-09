# [Preliminary Work] `verified-sf-dtha`: Formal Falsification and Pairing-Free Puncturable 4-DH Repair of 5G Digital-Twin Handover Authentication (`DTHA`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository contains an **unrefereed preliminary working draft** ([`paper/main.pdf`](paper/main.pdf)), standalone 256-bit `secp256k1` C11 evaluation code ([`experiments/sf_dtha_eval.c`](experiments/sf_dtha_eval.c)), and **28 zero-`sorry` Lean 4.31.0 theorems** ([`VerifiedSFDTHA/`](VerifiedSFDTHA/)). Everything in this repository is provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic verification and peer discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for the external **DTHA** scheme (*DTHA: A Digital Twin-Assisted Handover Authentication Scheme for 5G and Beyond*, `arXiv:2506.11669v1`, and official ProVerif simulation repository `GuanjieLi/DTHA`) belong exclusively to its original authors (**Guanjie Li, Tom H. Luan, Chengzhe Lai, Jinkai Zheng, and Rongxing Lu**). This repository establishes an independent reference formal verification, empirical security audit, and preliminary repaired construction (**`SF-DTHA`**).

---

## Problems Uncovered in `DTHA` (`arXiv:2506.11669v1` & `DTHA.pv`) & How `SF-DTHA` Repairs Them

We audited every protocol equation, Theorem 1 RoR game transition, batch-verification formula, and line of official `DTHA.pv` over 256-bit `secp256k1` ($p = 2^{256} - 2^{32} - 977$, prime subgroup order $q$). Across **1,000 Monte Carlo trials (`10,000` 10-cell trajectory handovers)** in standalone C11 (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on AMD Ryzen TR 7960X), we uncovered five protocol and formal-verification breaks (`ATK-1` through `ATK-5`) and constructed **`SF-DTHA`** to eliminate all five while dropping **all bilinear pairings (`2 → 0`)** and keeping the single-packet **`288`-bit (`2.10 µs`)** wireless attachment:

| ID | Vulnerability in `DTHA` (`arXiv:2506.11669v1` & `DTHA.pv`) | Empirical Break Rate (`DTHA` / `DTHA*`) | How `SF-DTHA` Repairs It | Empirical Rate (`SF-DTHA`) |
| :--- | :--- | :---: | :--- | :---: |
| **`ATK-1`** | **Compromised Digital Twin `Corrupt(DT_j)` Full Dual-Sided MitM & Wireless `MD_i` Impersonation** (Refutes §III-B threat model, Theorem 1, & §V-D2 line 943): `AMF_1`'s delegation $\delta_j = sk_{a1} + x_{a1} h_1 + r_j h_2 \bmod q$ (`Eq. 1`, lines 400–405) omits $A_i$ and $pk_i$. Holding `(sk_j, \delta_j, k_{ij})` and **zero** `MD_i` or `gNB_2` secrets, `DT_j` substitutes $\tilde{A}_i = \tilde{a} P$ in Step 1 (`100%` accepted by `gNB_2`) and $\tilde{C}_{g2} = \tilde{c} P$ in Step 3d (`100%` accepted by `MD_i`) to compute both session keys and impersonate `MD_i` over the air. | **`1000 / 1000` (`100%` MitM & MD impersonation)** | Locks $(\mathsf{PID}_m, A_{i,m}, E_{i,m}, D_{j,m})$ inside `AMF_1`'s pairing-free Schnorr delegation $\delta_m = sk_{a1} + r_m h_{1,m} \bmod q$ and authenticates `gNB_m`'s $C_{gm}$ directly to `MD_i` via 4-DH confirmation tag $\mathsf{TAG}_{g,m}$ (`CDH(E_{i,m}, pk_{gm})`). | **`0 / 1000` MitM & `0 / 1000` impersonation** |
| **`ATK-2`** | **Trajectory-Wide Retroactive Perfect Forward Secrecy (`PFS`) Collapse** (Refutes Theorem 1 `Game_3` line 844, Table II, & §V-D6 line 995): Proactive pre-handover (§IV-C3 line 384, §IV-C4 line 472) generates $a_i$ once per domain so `DT_j` can pre-authenticate consecutive cells offline. `MD_i` retains $(sk_i, a_i, GUTI_i)$ across all $M$ handovers; one later `Corrupt(MD_i)` + passive wireless captures $(C_{g,m}, ID_{g,m})$ recovers $K_{i,m} = (a_i sk_i) C_{g,m}$ for **all** past cells. | **`10000 / 10000` (`100%` past trajectory keys broken)** | **Puncturable Blinded 4-DH Prekey Pool** ($B = 16$ one-time slots): computes $(K_1, K_2, K_3, K_4) = (c_{gm} E_{i,m}, sk_{gm} E_{i,m}, c_{gm} A_{i,m}, sk_{gm} A_{i,m})$ and **immediately zeroizes $(a_{i,m}, e_{i,m}) \leftarrow (0, 0)$** upon cell-$m$ verification, achieving full 4-quadrant eCK + trajectory PFS. | **`0 / 10000` PFS leaks & `0 / 1000` ESL breaks** |
| **`ATK-3a/b/c`** | **Cross-gNB Trajectory Tracking, Unweighted Batch-Splitting Forgery & 128-Bit `h_5` Leak** (Refutes Table II Unlinkability & Step 2c/3c): Step 1d transmits static `(GUTI_i, ID_j, A_i, R_j)` to every gNB; Step 2c (`line 453`) checks unweighted $\sum \lambda_j P$ (accepting $(\lambda_1 + \Delta, \lambda_2 - \Delta)$); Step 3c (`line 463`) XORs 256-bit $h_5 \in \mathbb{Z}_q^\ast$ with 128-bit $MAC_3$, exposing 128 bits of $h_5$. | **`1000 / 1000` tracked, `1000 / 1000` batch-forged & `128 b` leaked** | Fresh per-slot $(\mathsf{PID}_m, A_{i,m} = a_{i,m} pk_i, E_{i,m}, D_{j,m}, R_m, B_m)$ (`\Delta_{\mathrm{TV}} = 0` blinding bijection), 256-bit HMAC tags, and **128-bit small-exponent batch randomizers** $\eta_\ell \in [1, 2^{128}-1]$. | **`0 / 1000` linked** ($\mathsf{Adv} = 0.022$) & **`0 / 1000` batch-forged** |
| **`ATK-4`** | **`0%` Verbatim Honest Handover Completion**: Step 4e (`line 470`) sets $MAC_4 = H_4(TIK_i^\ast, TID_i, TS_4)$ while Step 5a (`line 474`) checks $MAC_4 \stackrel{?}{=} H_2(TIK_i^\ast, TID_i, TS_4)$ ($H_2 \neq H_4$, `line 326`), and Step 4b (`line 467`) cites undefined $x_i$. | **`0 / 1000` (`0%` verbatim completion)** | Domain-separated $\mathrm{HMAC}^{128}_{TIK_m^\ast}(TID_m, TS_4)$ consistently defined across MD and gNB over `288`-bit single-packet wireless ACK. | **`1000 / 1000` (`100%` honest completion)** |
| **`ATK-5`** | **100% Vacuous-Deadlock Collapse of Official `DTHA.pv` ProVerif Proof**: `DTHA.pv` deadlocks on 100% of honest runs across 5 term mismatches (`con1(h3,h4)` vs nested `con1(con1(h1,h2),con1(h3,h4))`, `A = a * pk_a` vs `pk_i` with zero DH equation, `xC_g` vs `pk_g`, `H7` vs `H1`, and 3-tuple `termV` vs 7-tuple `acceptsgNB`), making all 5 Fig. 5(b) queries hold vacuously (`false ==> ...`). | **`0 / 1000` `termV` / `termgNB` reachability** | Non-vacuously reachable correspondence with matching session transcripts and explicit 28-theorem Lean 4.31.0 mechanization. | **`1000 / 1000` non-vacuous reachability** |

---

## What We Accomplished & 28-Theorem Lean 4.31.0 Verification Map

All **28 exported theorems** across five modular Lean 4.31.0 files compile from scratch with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit (`VerifiedSFDTHA/Audit/Axioms.lean`) with **zero `sorry`**, **zero custom `axiom`**, and only standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| ID | Lean 4.31.0 Declaration | Module | Formalized Mathematical Result |
| :---: | :--- | :--- | :--- |
| `T1` | `dtha_honest_key_agreement` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | Patched `DTHA*` commutative shared-secret identity |
| `T2` | `atk1a_rogue_dt_unbound_ai_impersonates_md` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | `ATK-1a`: Unbound $A_i$ lets `Corrupt(DT_j)` pass Step 2c and compute `gNB`'s exact key |
| `T3` | `atk1b_rogue_dt_dual_mitm_hijacks_md` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | `ATK-1b`: `Corrupt(DT_j)` substitutes $\tilde{C}_{g2}$ to compute `MD_i`'s exact key |
| `T4` | `sf_dtha_4dh_agreement` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | Exact 4-component key agreement $(K_1, K_2, K_3, K_4)$ in `SF-DTHA` |
| `T5` | `sf_dtha_schnorr_delegation_completeness_and_extraction` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | Pairing-free `AMF_1` Schnorr delegation completeness & 2-transcript witness extraction |
| `T6` | `sf_dtha_rogue_dt_cannot_forge_k2_without_eim_or_skg` | `ATK1RogueTwinMitMAnd4DHRepair.lean` | Any substituted $\tilde{c} \neq sk_{gm}$ mismatches $K_2 = e_{i,m} sk_{gm}$ when $e_{i,m} \neq 0$ |
| `T7` | `atk2_dtha_static_ai_breaks_all_historical_pfs` | `ATK2RetroactivePFSAndPuncturablePool.lean` | `ATK-2`: Retained domain-static $a_i$ exposes 100% of past trajectory keys under `Corrupt(MD_i)` |
| `T8` | `sf_puncture_slot_zeroizes_ephemerals` | `ATK2RetroactivePFSAndPuncturablePool.lean` | Puncturing slot $m$ zeroizes $(a_m, e_m) = (0, 0)$ while preserving unvisited slots $m' \neq m$ |
| `T9` | `sf_punctured_trajectory_zero_residual_witness` | `ATK2RetroactivePFSAndPuncturablePool.lean` | Prefix-punctured trajectory leaves zero residual witnesses across all completed cells |
| `T10` | `sf_eck_quadrant1_pfs_bijection` | `ATK2RetroactivePFSAndPuncturablePool.lean` | Quadrant-1 `(sk_i, sk_g)` PFS: $e_{i,m} \mapsto e_{i,m} c_{gm}$ ($K_1$) is a bijection on `ZMod q` |
| `T11` | `sf_eck_quadrant2_esl_bijection` | `ATK2RetroactivePFSAndPuncturablePool.lean` | Quadrant-2 `(a_{i,m}, e_{i,m}, c_{gm})` ESL: $sk_i \mapsto (a_{i,m} sk_i) sk_{gm}$ ($K_4$) is a bijection |
| `T12` | `sf_eck_quadrants_3_and_4_cross_bijections` | `ATK2RetroactivePFSAndPuncturablePool.lean` | Quadrants 3 & 4 cross leakages: $K_2$ and $K_3$ are bijections over uncompromised secrets |
| `T13` | `atk3a_dtha_static_quadruple_links_all_handovers` | `ATK3TrackingAndBatchSplittingRepair.lean` | `ATK-3a`: Identical `(GUTI_i, ID_j, A_i, R_j)` header across all intra-AMF handovers |
| `T14` | `atk3b_dtha_unweighted_batch_splitting_forgery` | `ATK3TrackingAndBatchSplittingRepair.lean` | `ATK-3b`: $(\lambda_1 + \Delta, \lambda_2 - \Delta)$ ($\Delta \neq 0$) passes unweighted batch sum |
| `T15` | `atk3c_dtha_width_mismatched_xor_leaks_lower_128bits` | `ATK3TrackingAndBatchSplittingRepair.lean` | `ATK-3c`: 256-bit $\oplus$ 128-bit padded MAC exposes lower 128-bit word verbatim |
| `T16` | `sf_blinded_key_bijection_unlinkability` | `ATK3TrackingAndBatchSplittingRepair.lean` | Per-slot key blinding $a_{i,m} \mapsto a_{i,m} pk_i$ is a uniform bijection on `ZMod q` |
| `T17` | `sf_randomized_batch_detects_splitting_forgery` | `ATK3TrackingAndBatchSplittingRepair.lean` | Randomizer weights $(\eta_1, \eta_2)$ detect splitting forgery whenever $\eta_1 \neq \eta_2$ |
| `T18` | `atk4_verbatim_dtha_step5_rejects_when_h4_ne_h2` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `ATK-4`: Verbatim $H_4 \neq H_2$ rejects 100% of honest handovers at Step 5a |
| `T19` | `atk5a_proverif_con1_depth_mismatch_deadlock` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `ATK-5a`: Free constructor tree `con1(h3,h4)` never unifies with depth-2 nested `con1` |
| `T20` | `atk5b_proverif_checksign1_ignores_public_keys` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `ATK-5b`: `DTHA.pv` `checksign1` ignores verification public keys `(x1, x2)` |
| `T21` | `atk5c_proverif_event_tuple_arity_disjoint` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `ATK-5c`: 3-tuple `termV` and 7-tuple `acceptsgNB` payloads can never unify |
| `T22` | `atk5d_proverif_vacuous_implication_on_deadlock` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `ATK-5d`: Deadlocked (`¬reach_termV`) processes satisfy correspondence vacuously |
| `T23` | `sf_dtha_non_vacuous_reachability_and_correspondence` | `ATK4CompletenessAndATK5ProVerifVacuity.lean` | `SF-DTHA` achieves non-vacuous Step 5 acceptance and arity-matched correspondence |
| `T24` | `sf_dtha_delegation_and_request_schnorr_completeness` | `SFDTHAProtocolComplete.lean` | Single-request pairing-free Schnorr delegation + twin signature completeness |
| `T25` | `sf_dtha_randomized_batch_completeness` | `SFDTHAProtocolComplete.lean` | $n$-request 128-bit weighted batch verification completeness |
| `T26` | `sf_dtha_online_wireless_uplink_288_bits_and_zero_pairings` | `SFDTHAProtocolComplete.lean` | Exact `288`-bit single-packet wireless ACK & `2 → 0` pairing elimination |
| `T27` | `sf_dtha_game_hop_ror_security_bound` | `SFDTHAProtocolComplete.lean` | Multi-hop RoR 4-quadrant eCK triangle-inequality security bound |
| `T28` | `sf_dtha_end_to_end_security_capstone` | `SFDTHAProtocolComplete.lean` | Unified 4-DH, Schnorr, batch soundness, puncturable PFS, unlinkability & RoR capstone |

---

## Same-Machine 256-Bit `secp256k1` C11 Microbenchmarks (AMD Ryzen TR 7960X)

| Operation (AMD Ryzen TR 7960X, `Clang 22 -O3 -std=c11`) | `DTHA` / `DTHA*` | `SF-DTHA` (Ours) |
| :--- | :---: | :---: |
| Bilinear Pairings per Delegation | `2` pairings (`3.63 ms` in Table IV) | **`0` pairings (`0.315 ms` amortized / HO)** |
| Full Proactive Intra-AMF Handover (`DT <-> gNB` + `MD` pre-derive) | `0.906 ms` | **`0.892 ms` (full 4-DH!)** |
| Online Cell-Entry Wireless Attachment (`MD -> gNB` 288-bit ACK) | `0%` verbatim (`H4 != H2`) | **`2.10 µs` (`288` bits, `100%` valid)** |
| `gNB` Verification Latency per Request (`Single` / `Batch-8` / `Batch-16`) | Unweighted (`100%` splitting-forgeable) | **`0.199` / `0.136` / `0.134 ms` (`2^{-128}` sound)** |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Reconciling Offline Twin Pre-Handover With True Per-Cell Forward Secrecy**:
   - *Open Problem*: Proactive handover requires `DT_j` to initiate key setup with upcoming cells while `MD_i` is still attached to the previous cell without waking `MD_i` per candidate cell; using one domain-wide scalar $a_i$ (as in `DTHA`) destroys PFS across all past cells upon later `MD_i` compromise (`ATK-2`).
   - *Our Solution*: `MD_i` pre-commits a compact batch of $B = 16$ one-time blinded pairs $(A_{i,m} = a_{i,m} pk_i, E_{i,m} = e_{i,m} P)$ (`1 KiB` RAM) during pairing-free `AMF_1` delegation and **punctures slot $m$ (`(a_{i,m}, e_{i,m}) ← (0, 0)`)** immediately upon verifying cell $m$'s Step 3 notification (`T8–T10`).
2. **Achieving Full 4-Quadrant eCK Security Simultaneously With Statistical Cross-gNB Anonymity**:
   - *Open Problem*: Standard 4-DH / HMQV exposes static $pk_i$ to every `gNB` (linking the mobile device across cells), whereas dropping $pk_i$ altogether loses ESL resistance when both ephemerals $(e_{i,m}, c_{gm})$ leak.
   - *Our Solution*: By combining fresh per-slot blinded long-term point $A_{i,m} = a_{i,m} pk_i$ (`T16` bijection, uniform and unlinkable across cells) with fresh ephemeral $E_{i,m} = e_{i,m} P$ inside $(K_1, K_2, K_3, K_4)$ (`T10–T12`), `SF-DTHA` hides `MD_i`'s identity from colluding `gNB`s while requiring $\mathrm{CDH}(pk_i, pk_{gm})$ even when all per-slot ephemerals $(a_{i,m}, e_{i,m}, c_{gm})$ leak!
3. **Preventing Silent Vacuous Truth in Symbolic Protocol Verification (`ATK-5`)**:
   - *Open Problem*: Implication queries `inj-event(termMD(...)) ==> inj-event(acceptsgNB(...))` evaluate to `true` whenever `termMD` is unreachable due to constructor/hash typos (`DTHA.pv`).
   - *Our Solution*: We mechanized both the free term-algebra deadlock proof (`T19–T22`) and an explicit non-vacuous reachability witness (`T23`), pairing symbolic correspondence with executable C11 end-to-end assertions.

---

## Repository Structure & Reproducibility

```text
verified-sf-dtha/
├── VerifiedSFDTHA.lean                                     # Root Lean 4.31.0 library import
├── VerifiedSFDTHA/
│   ├── ATK1RogueTwinMitMAnd4DHRepair.lean                  # T1-T6: Corrupt(DT) MitM & 4-DH + Schnorr delegation repair
│   ├── ATK2RetroactivePFSAndPuncturablePool.lean           # T7-T12: 10k trajectory PFS collapse & puncturable 4-quadrant eCK
│   ├── ATK3TrackingAndBatchSplittingRepair.lean            # T13-T17: Tracking, 128b leak, batch splitting & randomizer fix
│   ├── ATK4CompletenessAndATK5ProVerifVacuity.lean         # T18-T23: Verbatim H4!=H2 failure & DTHA.pv vacuous deadlock
│   ├── SFDTHAProtocolComplete.lean                         # T24-T28: Batch completeness, 288b/0-pairing budget & capstone
│   └── Audit/Axioms.lean                                   # #print axioms zero-sorry audit across all 28 theorems
├── paper/
│   ├── main.pdf                                            # 4-page IEEEtran preliminary working paper
│   ├── main.tex                                            # IEEEtran LaTeX manuscript source
│   ├── refs.bib                                            # Bibliography
│   └── figures/fig_dtha_evaluation.pdf                     # 3-panel C11 secp256k1 evaluation figure
└── experiments/
    ├── sf_dtha_eval.c                                      # Standalone C11 256-bit secp256k1 falsification & benchmark suite
    ├── build_c11.bat                                       # Deterministic Clang 22 -O3 -Wall -Wextra -Werror build script
    ├── benchmark_results.json                      # 1,000-trial / 10,000-handover raw JSON results (AMD Ryzen TR 7960X)
    └── plot_dtha_figures.py                                # Figure generator
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
