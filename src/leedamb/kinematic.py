"""Kinematic LEED spot positions at normal incidence (geometry only, no intensities).

Conventions: `A` (2×2, Å) has the surface lattice vectors as COLUMNS; reciprocal basis
B = 2π (A⁻¹)ᵀ, so Aᵀ B = 2π I. Superstructure matrix M (Park–Madden): superlattice vector
b_i = Σ_j M_ij a_j, i.e. A_super = A Mᵀ. Beam indices (h, k) are in (1×1) reciprocal units
(½-order beams have 0.5). A beam G emerges iff |G| ≤ k (Ewald cutoff); polar angle
sin θ = |G|/k. Screen positions are as seen from behind along the beam axis:
hemispherical r = R sin θ, flat r = L tan θ.
"""

from __future__ import annotations

import itertools
import re
from pathlib import Path

import numpy as np
import pandas as pd
from matplotlib.figure import Figure  # Agg canvas, no pyplot global state
from matplotlib.patches import Circle
from scipy import constants

# k = √(2 mₑ E)/ħ in Å⁻¹ per √eV (≈ 0.5123), non-relativistic
K_PER_SQRT_EV = np.sqrt(2 * constants.m_e * constants.e) / constants.hbar * 1e-10
WOOD = re.compile(r"(?P<c>[pc]?)\((?P<m>[\d.√]+)[x×](?P<n>[\d.√]+)\)(?:R(?P<angle>-?[\d.]+)°?)?\Z")


def k_inv_angstrom(energy_eV):
    return K_PER_SQRT_EV * np.sqrt(energy_eV)


def reciprocal(A: np.ndarray) -> np.ndarray:
    """B = 2π (A⁻¹)ᵀ: columns b1, b2 with a_i · b_j = 2π δ_ij."""
    return 2 * np.pi * np.linalg.inv(np.asarray(A, float)).T


def _length(s: str) -> float:
    coef, root, radicand = s.partition("√")
    return float(coef or 1) * float(radicand) ** 0.5 if root else float(s)


def wood_to_matrix(wood: str, A: np.ndarray) -> np.ndarray:
    """Integer M of a Wood notation such as "p(2x1)", "c(2x2)", "(√3x√3)R30°"."""
    m = WOOD.match(wood.replace(" ", "").replace("sqrt", "√"))
    if m is None:
        raise ValueError(f"not a Wood notation: {wood!r}")
    t = np.radians(float(m["angle"] or 0))
    rot = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
    A = np.asarray(A, float)
    sup = rot @ A @ np.diag([_length(m["m"]), _length(m["n"])])
    M = (np.linalg.inv(A) @ sup).T
    if m["c"] == "c":  # primitive cell of the centred one
        M = np.array([[0.5, 0.5], [-0.5, 0.5]]) @ M
    if not np.allclose(M, np.round(M), atol=0.05):  # Wood angles are rounded in the literature
        raise ValueError(f"{wood} is not commensurate with this lattice")
    return np.round(M).astype(int)


def lattice_ops(A: np.ndarray) -> list[np.ndarray]:
    """Point group of the 2D lattice as integer matrices S on fractional coordinates
    (A S = R A with R orthogonal), identity first. Entries in {-1,0,1} suffice for a
    reduced basis."""
    g = np.asarray(A, float).T @ np.asarray(A, float)
    cands = (np.reshape(e, (2, 2)) for e in itertools.product((-1, 0, 1), repeat=4))
    ops = [s for s in cands if abs(round(np.linalg.det(s))) == 1 and np.allclose(s.T @ g @ s, g)]
    return sorted(ops, key=lambda s: not np.array_equal(s, np.eye(2)))


def cartesian_ops(A: np.ndarray) -> list[np.ndarray]:
    """The same point group as Cartesian orthogonal matrices R = A S A⁻¹."""
    A = np.asarray(A, float)
    return [A @ s @ np.linalg.inv(A) for s in lattice_ops(A)]


# name -> (rotation order, fixed mirror axis in degrees from a1 or None, uses `mirror_deg`)
_GROUPS = {
    "1": (1, None, False), "2": (2, None, False), "3": (3, None, False),
    "4": (4, None, False), "6": (6, None, False),
    "m": (1, 0.0, True), "2mm": (2, 0.0, True), "4mm": (4, 0.0, True), "6mm": (6, 0.0, True),
    "3m1": (3, 90.0, False), "31m": (3, 0.0, False),
}


def surface_ops(A: np.ndarray, name: str, mirror_deg: float = 0.0) -> list[np.ndarray]:
    """Explicit surface point group as integer matrices S on fractional coordinates
    (same convention as `lattice_ops`, identity first), for `domains(..., ops=...)`.

    All angles are measured from a1 (counter-clockwise, Cartesian). A mirror "at φ" is the
    reflection across the line through the origin along φ. Settings:
      '1', '2', '3', '4', '6'  pure rotations about the origin.
      'm'    one mirror at `mirror_deg` (default 0: mirror line along a1).
      '2mm'  C2 + mirrors at `mirror_deg` and `mirror_deg`+90. Default 0: mirrors along a1
             and a2 of a square/rectangular cell (GaAs(001) with the primitive 1×1 cell
             along [110]/[1-10]). `mirror_deg=45` puts them on the diagonals.
      '4mm'  C4 + mirrors at 0, 45, 90, 135 (square holohedry; `mirror_deg` only picks the same group).
      '6mm'  C6 + mirrors every 30° (hexagonal holohedry).
      '3m1'  C3 + mirrors at 30, 90, 150: mirror lines PERPENDICULAR to a1, a1 along the
             close-packed row. This is p3m1, the fcc(111) surface group (the bulk mirror
             planes {110} are normal to the close-packed rows).
      '31m'  C3 + mirrors at 0, 60, 120: mirror lines ALONG a1 (p31m).
    Raises ValueError if an operation is not an integer matrix on this lattice (the group is
    not a subgroup of its holohedry, e.g. diagonal mirrors on a generic rectangular cell)."""
    try:
        order, mir, free = _GROUPS[name]
    except KeyError:
        raise ValueError(f"unknown point group {name!r}; choose from {sorted(_GROUPS)}") from None
    A = np.asarray(A, float)
    a1 = np.degrees(np.arctan2(A[1, 0], A[0, 0]))

    def to_S(R):
        S = np.linalg.inv(A) @ R @ A
        if not np.allclose(S, np.round(S), atol=1e-6):
            raise ValueError(f"point group {name!r} (mirror_deg={mirror_deg}) is not a symmetry of this lattice")
        return np.round(S).astype(int)

    def rot(deg):
        t = np.radians(deg)
        return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])

    def mirror(deg):
        t = 2 * np.radians(deg + a1)
        return np.array([[np.cos(t), np.sin(t)], [np.sin(t), -np.cos(t)]])

    gens = [to_S(rot(360 / order))] if order > 1 else []
    if mir is not None:
        gens.append(to_S(mirror(mirror_deg if free else mir)))
        if name == "2mm":
            gens.append(to_S(mirror(mirror_deg + 90)))
    group = {(1, 0, 0, 1)}
    todo = [np.eye(2, dtype=int)]
    while todo:
        x = todo.pop()
        for g in gens:
            y = g @ x
            if tuple(y.ravel()) not in group:
                group.add(tuple(y.ravel()))
                todo.append(y)
    return [np.array(t).reshape(2, 2) for t in sorted(group, key=lambda t: (t != (1, 0, 0, 1), t))]


def same_lattice(M1: np.ndarray, M2: np.ndarray) -> bool:
    """Rows of M1 and M2 span the same superlattice (M1 = U M2 with U unimodular)."""
    u = np.asarray(M1, float) @ np.linalg.inv(np.asarray(M2, float))
    return bool(np.allclose(u, np.round(u), atol=1e-8) and np.isclose(abs(np.linalg.det(u)), 1))


def domains(
    M: np.ndarray, A: np.ndarray, ops: list[np.ndarray] | str | None = None
) -> list[np.ndarray]:
    """Distinct superlattices symmetry-equivalent to M (rotational/mirror domains), M first.
    A rotation R = A S A⁻¹ maps A Mᵀ to A (M Sᵀ)ᵀ. `ops` defaults to the lattice point group,
    which is too high for substrates of lower symmetry (pass the surface's own ops, or a
    group name for `surface_ops`, then)."""
    found = [np.asarray(M, int)]
    if isinstance(ops, str):
        ops = surface_ops(A, ops)
    for s in lattice_ops(A) if ops is None else ops:
        d = found[0] @ np.asarray(s).T
        if not any(same_lattice(d, e) for e in found):
            found.append(np.round(d).astype(int))
    return found


def _domain_beams(A: np.ndarray, M: np.ndarray, k: float) -> np.ndarray:
    """(h, k) in (1×1) units of every superlattice rod with |G| ≤ k."""
    Bs = reciprocal(np.asarray(A, float) @ np.asarray(M, float).T)
    n = int(np.ceil(k * np.linalg.norm(np.linalg.inv(Bs), axis=1).max())) + 1
    mn = np.array(list(itertools.product(range(-n, n + 1), repeat=2)), float)
    G = mn @ Bs.T
    keep = np.linalg.norm(G, axis=1) <= k * (1 + 1e-12)
    return np.round(mn[keep] @ np.linalg.inv(np.asarray(M, float)).T, 9)  # hk = M⁻¹ (m, n)


def beams(
    A: np.ndarray,
    energy_eV: float,
    M: np.ndarray | str | None = None,
    domains_: bool | list[np.ndarray] = True,
    screen: str = "hemispherical",
    distance: float = 1.0,
    group: str | list[np.ndarray] | None = None,
) -> pd.DataFrame:
    """Emerging beams at normal incidence, one row per distinct spot (domains overlaid).

    Columns: h, k (1×1 units), kx, ky, k_par (Å⁻¹), theta_deg (polar), phi_deg (azimuth),
    x, y (screen, units of `distance` = R or L), fractional, domains (indices into the
    domain list that produce the spot). `domains_`: True = all lattice-symmetry domains,
    False = only M, or an explicit list of matrices. `group` (name for `surface_ops`, or
    ops list) replaces the lattice holohedry when generating domains; default unchanged."""
    A = np.asarray(A, float)
    M = np.eye(2, dtype=int) if M is None else wood_to_matrix(M, A) if isinstance(M, str) else M
    ds = domains(M, A, group) if domains_ is True else [M] if domains_ is False else list(domains_)
    k = float(k_inv_angstrom(energy_eV))
    spots: dict[tuple[float, float], list[int]] = {}
    for i, d in enumerate(ds):
        for hk in map(tuple, _domain_beams(A, d, k) + 0.0):  # + 0.0 turns -0.0 into 0.0
            spots.setdefault(hk, []).append(i)
    hk = np.array(sorted(spots), float).reshape(-1, 2)
    G = hk @ reciprocal(A).T
    kpar = np.linalg.norm(G, axis=1)
    theta = np.arcsin(np.clip(kpar / k, 0, 1))
    phi = np.arctan2(G[:, 1], G[:, 0])
    if screen == "hemispherical":
        r = distance * np.sin(theta)
    elif screen == "flat":
        r = distance * np.tan(theta)  # grazing beams (θ → 90°) never reach a flat screen
    else:
        raise ValueError(f"screen must be 'hemispherical' or 'flat', not {screen!r}")
    df = pd.DataFrame({
        "h": hk[:, 0], "k": hk[:, 1], "kx": G[:, 0], "ky": G[:, 1], "k_par": kpar,
        "theta_deg": np.degrees(theta), "phi_deg": np.degrees(phi),
        "x": r * np.cos(phi), "y": r * np.sin(phi),
        "fractional": ~np.isclose(hk, np.round(hk)).all(axis=1),
        "domains": [spots[tuple(v)] for v in hk],
    })
    df.attrs |= {"energy_eV": energy_eV, "k": k, "screen": screen, "distance": distance,
                 "domain_matrices": [d.tolist() for d in map(np.asarray, ds)]}
    return df.sort_values(["k_par", "h", "k"], ignore_index=True)


def plot_pattern(df: pd.DataFrame, path: str | Path, title: str = "") -> Path:
    """Scatter of screen positions; integer-order spots filled, fractional-order hollow."""
    path = Path(path)
    fig = Figure(figsize=(5, 5))
    ax = fig.subplots()
    r = df.attrs.get("distance", 1.0)
    ax.add_patch(Circle((0, 0), r, fill=False, color="0.6", lw=0.8))
    whole = df[~df["fractional"]]
    frac = df[df["fractional"]]
    ax.scatter(whole["x"], whole["y"], s=40, c="k", label="integer order")
    ax.scatter(frac["x"], frac["y"], s=25, facecolors="none", edgecolors="C3",
               label="fractional order")
    for row in whole.itertuples():
        ax.annotate(f"{row.h:g},{row.k:g}", (row.x, row.y), fontsize=6,
                    xytext=(3, 3), textcoords="offset points")
    lim = 1.1 * max(r, float(np.abs(df[["x", "y"]].to_numpy()).max(initial=0)))
    ax.set(xlim=(-lim, lim), ylim=(-lim, lim), aspect="equal",
           title=title or f"E = {df.attrs.get('energy_eV', '?')} eV")
    ax.legend(loc="lower right", fontsize=7)
    fig.savefig(path, dpi=120, bbox_inches="tight")
    return path
