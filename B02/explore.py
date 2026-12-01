"""Plot free-boundary finite truncations and the limiting level-zero projection."""
from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FormatStrFormatter
import numpy as np


def lane_weight(level):
    return 1 - Fraction(1, 2 ** (level + 1))


def truncation_weight(last_equation):
    """Keep equations through level N, with free values at level N+1."""
    return float(lane_weight(1) / lane_weight(last_equation + 1))


def polynomial(total, z):
    return 3 / 16 + total / 32 + total**2 / 4 + ((1 - total) * z - z**2) / 8


def projection(u, v, weight):
    """Solve the base equations after eliminating the two lanes."""
    y = np.zeros_like(u)
    for _ in range(48):
        z = (1 - weight) * y + weight * u
        w = (1 - weight) * y + weight * v
        total = z + w
        y_next = polynomial(total, z)
        if np.max(np.abs(y_next - y)) < 1e-14:
            return 0.5 + total / 4, y_next
        y = y_next
    raise RuntimeError("Base equation did not converge")


def endpoint(total, weight, right):
    """Solve a lower-edge equation by bisection in y on the local interval."""
    lo = np.zeros_like(total)
    hi = np.full_like(total, 0.5)
    for _ in range(48):
        y = (lo + hi) / 2
        edge = (1 - weight) * y
        z = total - edge if right else edge
        below_root = y < polynomial(total, z)
        lo = np.where(below_root, y, lo)
        hi = np.where(below_root, hi, y)
    return (lo + hi) / 2


def main():
    infinite_weight = float(lane_weight(1))
    subdivisions = np.linspace(0, 1, 301)
    u, v = np.meshgrid(subdivisions, subdivisions)
    x, y = projection(u, v, infinite_weight)
    binary = np.array([(0, 0), (0, 1), (1, 0), (1, 1)], dtype=float)
    x_binary, y_binary = projection(*binary.T, infinite_weight)

    total = np.linspace(7 / 16, 9 / 16, 401)
    x_local = 0.5 + total / 4
    left = endpoint(total, infinite_weight, right=False)
    right = endpoint(total, infinite_weight, right=True)
    top = polynomial(total, (1 - total) / 2)
    corner = (5 / 8, np.sqrt(4003) - 63)
    middle = len(total) // 2
    assert abs(left[middle] - corner[1]) < 1e-12
    assert abs(right[middle] - corner[1]) < 1e-12
    assert np.all(left[:middle] < right[:middle])
    assert np.all(right[middle + 1:] < left[middle + 1:])

    blue, orange, dark = "#246077", "#b44b20", "#182d38"
    fig, (full, local) = plt.subplots(1, 2, figsize=(10.7, 4.35), layout="constrained")
    full.scatter(x, y, s=1, color=blue, alpha=0.16, linewidths=0)
    full.scatter(x_binary, y_binary, s=35, facecolor="white", edgecolor=dark,
                 zorder=3, label="Extinction-vector projections")
    full.scatter(*corner, color=orange, s=28, zorder=5, label="Corner")
    full.set_title("Level-zero projection", loc="left", color=dark, weight="bold")
    full.legend(loc="upper left", frameon=False, fontsize=8)

    local.fill_between(x_local, np.minimum(left, right), top, color="#cfedf3",
                       label="Infinite projection")
    local.plot(x_local, top, color=blue, linewidth=1)
    local.plot(x_local[:middle + 1], left[:middle + 1], color=blue, linewidth=2,
               label="Lower arc before the corner")
    local.plot(x_local[middle:], right[middle:], color=orange, linewidth=2,
               label="Lower arc after the corner")
    for level, alpha in [(0, 0.85), (1, 0.60), (3, 0.35), (8, 0.20)]:
        weight = truncation_weight(level)
        lower = np.minimum(endpoint(total, weight, right=False),
                           endpoint(total, weight, right=True))
        local.plot(x_local, lower, color="0.35", linestyle="--", linewidth=0.8,
                   alpha=alpha, label="Finite lower boundaries" if level == 0 else None)
        print(f"N={level:<2}  lane weight={weight:.9f}  corner y={lower[middle]:.9f}")
    local.scatter(*corner, color=dark, s=28, zorder=5)
    local.set_title("The two lower arcs meet at x = 5/8", loc="left",
                    color=dark, weight="bold")
    local.set_xlim(x_local[0], x_local[-1])
    local.xaxis.set_major_formatter(FormatStrFormatter("%.3f"))
    local.legend(loc="upper left", frameon=False, fontsize=7.5)

    for axis in (full, local):
        axis.set_xlabel(r"$x=s_{X_0}$")
        axis.set_ylabel(r"$y=s_{Y_0}$")
        axis.spines[["top", "right"]].set_visible(False)
        axis.grid(color="#dde4e6", linewidth=0.55, alpha=0.72)
        axis.set_axisbelow(True)

    z_left, z_right = corner[1] / 4, 0.5 - corner[1] / 4
    dt_left = (9 / 32 - z_left / 8) / (1 - (0.5 - 2 * z_left) / 32)
    dz_right = (0.5 - 2 * z_right) / 8
    dt_right = (9 / 32 - z_right / 8 + dz_right) / (1 + dz_right / 4)
    print(f"Infinite corner={corner}, left slope={4 * dt_left:.9f}, "
          f"right slope={4 * dt_right:.9f}")
    fig.savefig(Path(__file__).with_name("Projection.png"), dpi=180)


if __name__ == "__main__":
    main()
