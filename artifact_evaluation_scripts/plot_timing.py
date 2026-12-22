import csv
import os
import sys
from typing import Any

import matplotlib
import matplotlib.font_manager
import matplotlib.pyplot as plt

matplotlib.use("Agg")

"""
Creates Matplotlib plots for Figure 7 (wall-clock time of the reconstructor on long Wishbone waveforms), 
which were later modified by hand in Inkscape for the paper. 

Note: the CSVs used by this script were first produced using `summarize_runs.py`.
"""

# Replace directories as appropriate
DATA_DIR = "artifact_evaluation_scripts/timing_data"
IMG_DIR = "artifact_evaluation_scripts/plots"
STEM = "bi_timing"

# Font used in paper template
FONT = "Linux Libertine"

BLUE = "#2E86C1"
GREEN = "#27AE60"

# Coordinates for different lines in the line graph
SOLID = (0, ())
DASHED = (0, (4, 1.8))
DASHDOT = (0, (5, 1.6, 1, 1.6))
DOTTED = (0, (1, 1.6))

WB_READER = "wb_reader_timing_aggregate_data.csv"
WB_WRITER = "wb_writer_timing_aggregate_data.csv"
ETHMAC = "ethmac_timing_aggregate_data.csv"

PANELS: list[dict[str, Any]] = [
    {
        "x": "cycles_thousands",
        "title": "Wishbone Stream Reader/Writer Manager/Subordinate",
        "xlabel": "Clock cycles processed (thousands)",
        "series": [
            (WB_READER, "data_full", BLUE, SOLID, "17 protocols, reader manager"),
            (
                WB_READER,
                "control_full",
                BLUE,
                DASHED,
                "17 protocols, reader subordinate",
            ),
            (
                WB_WRITER,
                "data_full",
                BLUE,
                DASHDOT,
                "17 protocols, writer manager",
            ),
            (
                WB_WRITER,
                "control_full",
                BLUE,
                DOTTED,
                "17 protocols, writer subordinate",
            ),
            (
                WB_READER,
                "data_reduced",
                GREEN,
                SOLID,
                "3 protocols, reader manager",
            ),
            (
                WB_READER,
                "control_reduced",
                GREEN,
                DASHED,
                "4 protocols, reader subordinate",
            ),
            (
                WB_WRITER,
                "data_reduced",
                GREEN,
                DASHDOT,
                "3 protocols, writer manager",
            ),
            (
                WB_WRITER,
                "control_reduced",
                GREEN,
                DOTTED,
                "4 protocols, writer subordinate",
            ),
        ],
        "legend_cols": 2,
        "headroom": 1.95,
    },
    {
        "x": "cycles_millions",
        "title": "OpenCores Ethernet Wishbone Interface",
        "xlabel": "Clock cycles processed (millions)",
        "series": [
            (ETHMAC, "full", BLUE, SOLID, "All 17 Wishbone Protocols"),
            (ETHMAC, "reduced", GREEN, SOLID, "5 protocols"),
        ],
        "legend_cols": 1,
        "headroom": 1.42,
    },
]


def load(name):
    try:
        with open(f"{DATA_DIR}/{name}") as f:
            rows = list(csv.DictReader(f))
    except FileNotFoundError:
        return None
    if not rows:
        return None
    return {k: [float(r[k]) for r in rows] for k in rows[0]}


def set_style():
    """Sets styling settings for Matplotlib"""
    if FONT not in {f.name for f in matplotlib.font_manager.fontManager.ttflist}:
        sys.exit(f"font {FONT!r} not available for matplotlib")
    plt.rcParams.update(
        {
            "font.family": FONT,
            "font.size": 7,
            "axes.labelsize": 7,
            "axes.titlesize": 7.5,
            "xtick.labelsize": 6.5,
            "ytick.labelsize": 6.5,
            "legend.fontsize": 6,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "svg.fonttype": "path",
            "axes.linewidth": 0.6,
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.major.size": 2.5,
            "ytick.major.size": 2.5,
        }
    )


def draw(ax, panel, data):
    xmax = 0
    top = 0
    for src, key, color, style, label in panel["series"]:
        cols = data[src]
        x = cols[panel["x"]]
        xmax = max(xmax, max(x))
        top = max(top, max(cols[f"{key}_max"]))
        ax.fill_between(
            x,
            cols[f"{key}_min"],
            cols[f"{key}_max"],
            color="#000000",
            alpha=0.18,  # Control transparency of grey band for the max/min range
            linewidth=0,
            zorder=1,
        )
        ax.plot(
            x,
            cols[f"{key}_mean"],
            color=color,
            linestyle=style,
            linewidth=1.1,
            label=label,
            zorder=2,
        )
    ax.set_xlim(0, xmax)
    ax.set_ylim(0, top * panel["headroom"])
    ax.set_title(panel["title"], pad=3)
    ax.set_xlabel(panel["xlabel"], labelpad=2)
    ax.set_ylabel("Elapsed time (s)", labelpad=2)
    ax.grid(axis="y", linestyle="--", linewidth=0.45, color="#b0b0b0", zorder=0)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(
        loc="upper left",
        frameon=False,
        ncol=panel["legend_cols"],
        handlelength=2.0,
        handletextpad=0.5,
        columnspacing=1.0,
        labelspacing=0.25,
        borderaxespad=0.2,
    )


def main():
    set_style()
    data = {}
    for panel in PANELS:
        for src, *_ in panel["series"]:
            if src not in data:
                cols = load(src)
                if cols is None:
                    sys.exit(
                        f"missing aggregate data in {src}, run summarize_runs.py first"
                    )
                data[src] = cols

    fig, axes = plt.subplots(2, 1, figsize=(3.3, 3.6))
    for ax, panel in zip(axes, PANELS):
        draw(ax, panel, data)
    fig.tight_layout(pad=0.3, h_pad=1.1)

    os.makedirs(IMG_DIR, exist_ok=True)
    for ext in ("pdf", "svg"):
        path = f"{IMG_DIR}/{STEM}.{ext}"
        fig.savefig(path)
        print(f"Wrote to {path}")


if __name__ == "__main__":
    main()
