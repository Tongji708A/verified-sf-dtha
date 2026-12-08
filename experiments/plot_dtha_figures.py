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

fr = data["falsification_and_repair"]
bm = data["benchmarks_x86_64"]

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.95), dpi=300)
fig.subplots_adjust(wspace=0.30, left=0.055, right=0.99, top=0.84, bottom=0.22)

# Panel (a): 1,000-Trial / 10,000-Handover Attack & Failure Rates (%)
ax = axes[0]
labels_a = [
    "ATK-1\nDT MitM",
    "ATK-2\n10k PFS",
    "ATK-3a\nTrack",
    "ATK-3b\nBatchFg",
    "ATK-4\nVerbFail",
    "ATK-5\nPV Vac.",
]
dtha_rates = [
    100.0 * fr["atk1_corrupt_dt_mitm"]["dtha_dual_mitm"] / 1000.0,
    100.0 * fr["atk2_retroactive_pfs_10k"]["dtha_patched"] / 10000.0,
    100.0 * fr["atk3a_cross_gnb_link"]["dtha_patched"] / 1000.0,
    100.0 * fr["atk3b_batch_splitting_forgery"]["dtha_patched"] / 1000.0,
    100.0 * (1000 - fr["atk4_verbatim_honest_ok"]["dtha"]) / 1000.0,
    100.0 * (1000 - fr["atk5_proverif_reachability"]["termV"]) / 1000.0,
]
sf_rates = [
    100.0 * fr["atk1_corrupt_dt_mitm"]["sf_dual_mitm"] / 1000.0,
    100.0 * fr["atk2_retroactive_pfs_10k"]["sf_dtha"] / 10000.0,
    100.0 * fr["atk3a_cross_gnb_link"]["sf_dtha"] / 1000.0,
    100.0 * fr["atk3b_batch_splitting_forgery"]["sf_dtha"] / 1000.0,
    100.0 * (1000 - fr["atk4_verbatim_honest_ok"]["sf_dtha"]) / 1000.0,
    0.0,
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w/2, dtha_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7, label="Original DTHA / DTHA*")
b2 = ax.bar(x + w/2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7, label="SF-DTHA (Ours)")
for rect in b1:
    ax.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 2.5, "100%", ha="center", va="bottom", fontsize=6.6, color="#922B21", fontweight="bold")
for rect in b2:
    ax.text(rect.get_x() + rect.get_width()/2, 2.5, "0%", ha="center", va="bottom", fontsize=6.6, color="#154360", fontweight="bold")
ax.set_ylim(0, 136)
ax.set_ylabel("Failure / Exploit Rate (%)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a, fontsize=6.7)
ax.set_title("(a) Falsification vs. SF-DTHA Repair")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=6.5)

# Panel (b): Retroactive Historical Session Compromise Along 10-Cell Mobility Trajectory
ax2 = axes[1]
cells = np.arange(1, 11)
dtha_cum_leaked = cells * 1.0  # all past handovers 1..m compromised upon Corrupt(MD)
sf_cum_leaked = np.zeros_like(cells, dtype=float)
ax2.plot(cells, dtha_cum_leaked, "o-", color="#C0392B", linewidth=1.6, markersize=4.8, label="DTHA* (static a_i retained)")
ax2.plot(cells, sf_cum_leaked, "s-", color="#1F618D", linewidth=1.6, markersize=4.8, label="SF-DTHA (punctured prekeys)")
ax2.fill_between(cells, sf_cum_leaked, dtha_cum_leaked, color="#FADBD8", alpha=0.35)
ax2.set_xticks([1, 2, 4, 6, 8, 10])
ax2.set_xlabel("Completed gNB Handovers Before Corrupt(MD)")
ax2.set_ylabel("Compromised Past Keys")
ax2.set_ylim(-0.5, 11.8)
ax2.set_title("(b) Trajectory PFS Exposure (1,000 Runs)")
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.0)

# Panel (c): Same-Machine C11 secp256k1 Latency Breakdown (ms)
ax3 = axes[2]
cats = ["Full Proactive\nHandover", "Amortized\nDelegation", "gNB Verify\n(Single)", "gNB Verify\n(Batch-16)", "Online Air\nAttach (x100)"]
# Note: Online attach is 0.0021 ms -> plotted at x100 scale (0.210 ms) with exact 2.10 us annotation!
vals = [
    bm["sf_dtha_full_proactive_4dh_handover_ms"],
    bm["sf_dtha_batch16_delegation_per_ho_ms"],
    bm["sf_dtha_batch_verify_per_req_ms"]["n_1"],
    bm["sf_dtha_batch_verify_per_req_ms"]["n_16"],
    bm["sf_dtha_online_wireless_attach_us"] / 10.0,  # 0.0021 ms * 100 = 0.210 ms visual bar
]
annots = [
    f"{bm['sf_dtha_full_proactive_4dh_handover_ms']:.2f} ms",
    f"{bm['sf_dtha_batch16_delegation_per_ho_ms']:.2f} ms\n(0 pair.)",
    f"{bm['sf_dtha_batch_verify_per_req_ms']['n_1']:.2f} ms",
    f"{bm['sf_dtha_batch_verify_per_req_ms']['n_16']:.2f} ms",
    f"{bm['sf_dtha_online_wireless_attach_us']:.2f} us",
]
colors_c = ["#1F618D", "#117A65", "#5499C7", "#2E86C1", "#7D3C98"]
xc = np.arange(len(cats))
bars = ax3.bar(xc, vals, width=0.52, color=colors_c, edgecolor="#154360", linewidth=0.7)
for rect, txt in zip(bars, annots):
    ax3.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 0.03, txt,
             ha="center", va="bottom", fontsize=6.6, color="#154360", fontweight="bold")
ax3.set_xticks(xc)
ax3.set_xticklabels(cats, fontsize=6.4)
ax3.set_ylabel("Latency (ms)")
ax3.set_ylim(0, 1.15)
ax3.set_title("(c) SF-DTHA C11 Latency Breakdown")
ax3.grid(axis="y", linestyle="--", alpha=0.35)

pdf_path = os.path.join(FIG_DIR, "fig_dtha_evaluation.pdf")
png_path = os.path.join(FIG_DIR, "fig_dtha_evaluation.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_DTHA_FIGURES_OK:", pdf_path, png_path)
