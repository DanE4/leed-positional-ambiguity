"""Shared style of the paper's figures: full preprint width (6.2 in, fits A4 and Letter with 1 in
margins), Computer Modern like the text (bundled cmr10 + mathtext cm; no LaTeX run, so the PDFs
stay deterministic), muted editorial palette with line style and marker as redundant greyscale codes."""

import matplotlib

matplotlib.use("Agg")

WIDTH_IN = 6.2
PALETTE = ["#1F4E79", "#C04838", "#2B7A5B"]  # deep navy, brick red, forest green
STYLES = ["-", "--", ":"]
MARKERS = ["o", "s", "^"]
RC = {
    "font.size": 8.5,
    "font.family": "serif",
    "font.serif": ["cmr10"],
    "mathtext.fontset": "cm",
    "axes.unicode_minus": False,
    "axes.formatter.use_mathtext": True,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.5,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.55,
    "ytick.major.width": 0.55,
    "xtick.major.size": 2.5,
    "ytick.major.size": 2.5,
    "pdf.fonttype": 42,
}


def assert_no_overlap(fig, pad_pt=1.0):
    """Fail if any two texts overlap, a text touches a marker or leaves its axes box, or two
    markers overlap without sharing a centre (concentric marks, e.g. a dot in a ring, are allowed)."""
    import numpy as np

    fig.canvas.draw()
    r = fig.canvas.get_renderer()
    px = fig.dpi / 72 * pad_pt
    texts = list(fig.texts)
    marks = []  # (x, y, radius) in display pixels
    for ax in fig.axes:
        texts += [t for t in ax.texts]
        if ax.axison:
            texts += [ax.xaxis.label, ax.yaxis.label]
            texts += [t for t in ax.get_xticklabels() + ax.get_yticklabels() if t.get_text()]
        for c in ax.collections:
            if not hasattr(c, "get_sizes") or not hasattr(c, "get_offsets"):
                continue
            xy = ax.transData.transform(c.get_offsets())
            if len(xy) == 0:
                continue
            rad = np.sqrt(np.broadcast_to(c.get_sizes(), (len(xy),))) / 2 * fig.dpi / 72
            box = ax.get_window_extent(r)
            marks += [(x, y, q) for (x, y), q in zip(xy, rad) if box.contains(x, y)]
    for ax in fig.axes:
        for t in ax.texts:
            if hasattr(t, "xy"):
                (x0, x1), (y0, y1) = sorted(ax.get_xlim()), sorted(ax.get_ylim())
                for qx, qy in (t.xy, t.xyann):
                    assert x0 <= qx <= x1 and y0 <= qy <= y1, f"arrow {t.get_text()!r} clipped"
    from matplotlib.text import Text
    boxes = [(t, Text.get_window_extent(t, r)) for t in texts if t.get_visible() and t.get_text()]
    for i, (t, b) in enumerate(boxes):
        for u, c in boxes[i + 1:]:
            assert not b.padded(px).overlaps(c), f"text overlap: {t.get_text()!r} / {u.get_text()!r}"
        for x, y, q in marks:
            cx, cy = min(max(x, b.x0), b.x1), min(max(y, b.y0), b.y1)
            assert np.hypot(x - cx, y - cy) > q + px, f"text {t.get_text()!r} touches a marker"
        if t.axes is not None and t in t.axes.texts:
            ab = t.axes.get_window_extent(r) if t.axes.axison else fig.bbox
            assert ab.x0 + px < b.x0 and b.x1 < ab.x1 - px and ab.y0 + px < b.y0 and b.y1 < ab.y1 - px, \
                f"text {t.get_text()!r} crosses the axes box"
    m = np.array(marks)
    if len(m):
        d = np.hypot(m[:, None, 0] - m[None, :, 0], m[:, None, 1] - m[None, :, 1])
        hit = (d > 1e-6) & (d < m[:, None, 2] + m[None, :, 2] + px)
        assert not hit.any(), f"{int(hit.sum()) // 2} pairs of markers overlap"
