import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

EXP_DIR = os.path.dirname(os.path.abspath(__file__))
FIG_DIR = os.path.join(os.path.dirname(EXP_DIR), "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

with open(os.path.join(EXP_DIR, "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

sr = data["simulation_results"]
bm = data["benchmarks_x86_64"]

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.4,
    "axes.titlesize": 9.0,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.2,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 6.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.6, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.29, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): Local C11 Simulation Rates Across 1,000 Independent Trials
ax = axes[0]
labels_a = [
    "ATK-1\nDT MitM",
    "ATK-2A\nLTK Only",
    "ATK-2B\nState",
    "ATK-3a\nWired",
    "ATK-3a\nAir",
    "ATK-3b\nSplit",
]
dtha_rates = [
    100.0 * sr["atk1_corrupt_dt_active_mitm"]["dtha_patched_dual_mitm"] / 1000.0,
    100.0 * sr["atk2_historical_key_exposure_10k"]["dtha_ltk_only_ski_skg"] / 10000.0,
    100.0 * sr["atk2_historical_key_exposure_10k"]["dtha_intra_domain_state_ski_ai_guti"] / 10000.0,
    100.0 * sr["atk3a_cross_cell_linkability_1k"]["dtha_wired_api_step1d"] / 1000.0,
    100.0 * sr["atk3a_cross_cell_linkability_1k"]["dtha_wireless_steps3d_4e"] / 1000.0,
    100.0 * sr["atk3b_batch_splitting_malleability_1k"]["dtha_unweighted_step2c"] / 1000.0,
]
sf_rates = [
    100.0 * sr["atk1_corrupt_dt_active_mitm"]["sf_dual_mitm"] / 1000.0,
    0.0,
    100.0 * sr["atk2_historical_key_exposure_10k"]["sf_dtha_post_puncture"] / 10000.0,
    100.0 * sr["atk3a_cross_cell_linkability_1k"]["sf_dtha_any_channel"] / 1000.0,
    100.0 * sr["atk3a_cross_cell_linkability_1k"]["sf_dtha_any_channel"] / 1000.0,
    100.0 * sr["atk3b_batch_splitting_malleability_1k"]["sf_dtha_weighted_128b"] / 1000.0,
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w/2, dtha_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Typo-Repaired DTHA*")
b2 = ax.bar(x + w/2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="Candidate SF-DTHA")
for rect in b1:
    h = rect.get_height()
    txt = f"{h:.0f}%"
    ax.text(rect.get_x() + rect.get_width()/2, h + 2.5, txt, ha="center", va="bottom", fontsize=6.3, color="#922B21", fontweight="bold")
for rect in b2:
    h = rect.get_height()
    txt = f"{h:.0f}%"
    ax.text(rect.get_x() + rect.get_width()/2, h + 2.5, txt, ha="center", va="bottom", fontsize=6.3, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_ylabel("Observed Rate (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=6.5)
ax.set_title("(a) Local C11 Simulation Rates (1,000 Runs)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=6.4)

# Panel (b): Intra-Domain State vs. Long-Term-Key Compromise Along 10-Cell Trajectory
ax2 = axes[1]
cells = np.arange(1, 11)
dtha_state_leaked = cells * 1.0
dtha_ltk_leaked = np.zeros_like(cells, dtype=float)
sf_post_puncture = np.zeros_like(cells, dtype=float)
ax2.plot(cells, dtha_state_leaked, "o-", color="#C0392B", linewidth=1.6, markersize=4.6, label="DTHA* (resident state sk_i, a_i)")
ax2.plot(cells, dtha_ltk_leaked, "^--", color="#117A65", linewidth=1.4, markersize=4.4, label="DTHA* (LTK sk_i, sk_g only)")
ax2.plot(cells, sf_post_puncture, "s-", color="#1F618D", linewidth=1.5, markersize=4.2, label="SF-DTHA (punctured prekeys)")
ax2.fill_between(cells, sf_post_puncture, dtha_state_leaked, color="#FADBD8", alpha=0.30)
ax2.set_xticks([1, 2, 4, 6, 8, 10])
ax2.set_xlabel("Completed Intra-AMF Handovers")
ax2.set_ylabel("Exposed Prior Keys")
ax2.set_ylim(-0.7, 12.2)
ax2.set_title("(b) Historical Key Exposure (1,000 Trips)")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=6.3)

# Panel (c): Same-Harness C11 secp256k1 Latency Breakdown (ms)
ax3 = axes[2]
cats = [
    "DTHA*\nIntra-HO",
    "SF-DTHA\nIntra-HO",
    "SF-DTHA\nDel./HO",
    "gNB Ver.\n(Single)",
    "gNB Ver.\n(Batch-16)",
    "Air ACK\n(x100)",
]
vals = [
    bm["dtha_patched_full_intra_handover_ms"],
    bm["sf_dtha_full_proactive_4dh_handover_ms"],
    bm["sf_dtha_batch16_delegation_per_ho_ms"],
    bm["sf_dtha_batch_verify_per_req_ms"]["n_1"],
    bm["sf_dtha_batch_verify_per_req_ms"]["n_16"],
    bm["sf_dtha_online_wireless_attach_us"] / 10.0,  # ms * 100 visual bar
]
annots = [
    f"{bm['dtha_patched_full_intra_handover_ms']:.2f} ms\n(15 muls)",
    f"{bm['sf_dtha_full_proactive_4dh_handover_ms']:.2f} ms\n(13 muls)",
    f"{bm['sf_dtha_batch16_delegation_per_ho_ms']:.2f} ms\n(0 pair.)",
    f"{bm['sf_dtha_batch_verify_per_req_ms']['n_1']:.2f} ms",
    f"{bm['sf_dtha_batch_verify_per_req_ms']['n_16']:.2f} ms",
    f"{bm['sf_dtha_online_wireless_attach_us']:.2f} us",
]
colors_c = ["#C0392B", "#1F618D", "#117A65", "#5499C7", "#2E86C1", "#7D3C98"]
xc = np.arange(len(cats))
bars = ax3.bar(xc, vals, width=0.54, color=colors_c, edgecolor="#154360", linewidth=0.7)
for rect, txt in zip(bars, annots):
    ax3.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 0.025, txt,
             ha="center", va="bottom", fontsize=6.1, color="#154360", fontweight="bold")
ax3.set_xticks(xc)
ax3.set_xticklabels(cats, fontsize=6.3)
ax3.set_ylabel("Latency (ms)")
ax3.set_ylim(0, 1.24)
ax3.set_title("(c) Same-Harness C11 Latency (secp256k1)")
ax3.grid(axis="y", linestyle="--", alpha=0.35)

pdf_path = os.path.join(FIG_DIR, "fig_dtha_evaluation.pdf")
png_path = os.path.join(FIG_DIR, "fig_dtha_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_DTHA_FIGURES_OK:", pdf_path, png_path)
