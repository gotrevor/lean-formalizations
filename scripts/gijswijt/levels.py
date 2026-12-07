#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Level-m counts N_m(u) = #proper prefixes of B^(m+1)_u with curling <= m.

m >= 2:  N_m(1) = 1,  N_m(u+1) = (m+1) N_m(u) - m * pw_m(u),
         pw_m(u) = "T^(m)... the prefix of A^(m+2) of length tau^(m+1)(u) ends in an (m+1)-th power".
m = 1:   N_1(u+1) = 2 N_1(u) - d(u)  (see t15.py).
t(m, n) = N_m(t(m+1, n)) + 1.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import gij  # noqa: E402


def ends_in_power(s, k):
    n = len(s)
    return any(all(s[n - (i + 1) * l:n - i * l] == s[n - l:] for i in range(1, k)) for l in range(1, n // k + 1))


def boundaries(m, length_needed):
    """tau^(m)(1..): cut positions of A^(m+1) at prefixes with curling <= m, up to length_needed."""
    segs, cuts = gij.glue_from_next(m, length_needed)
    A = "".join(segs)  # symbols are single digits only while values < 10
    return A, [None] + [c for c in cuts if c <= length_needed]


def N_level(m, U):
    """N_m(u) for u <= U, for m >= 2, via the recurrence; needs A^(m+2) up to tau^(m+1)(U)."""
    # tau^(m+1)(u) are cuts of A^(m+2); find enough of A^(m+2)
    L = 10
    while True:
        A, tau = boundaries(m + 1, L)
        if len(tau) - 1 >= U:
            break
        L *= 2
    N = {1: 1}
    pw = {}
    for u in range(1, U):
        pw[u] = ends_in_power(A[:tau[u]], m + 1)
        N[u + 1] = (m + 1) * N[u] - m * int(pw[u])
    return N, pw, A, tau


if __name__ == "__main__":
    for m, U in ((2, 11), (3, 6)):
        N, pw, A, tau = N_level(m, U)
        print(m, [N[u] for u in range(2, U + 1)], "pw at", [u for u in pw if pw[u]])
