#!/usr/bin/env -S uv run --quiet python3
"""Run the curling extension of a start string and print, per step, the curling number c,
the shortest witness period p, and the slack D = m - c*p (length of X) for the shortest-span
witness.  Usage: witness.py <start digits>"""
import sys

def curl_info(w):
    n = len(w); best = (1, n, 0)  # (k, p, slack) ; k=1 default witness Y = w
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n and w[n-(k+1)*p:n-k*p] == w[n-p:]:
            k += 1
        if k > best[0] or (k == best[0] and n - k*p > best[2]):
            best = (k, p, n - k * p)
    return best

def run(start, cap=100000):
    w = list(start); rows = []
    while len(w) < cap:
        k, p, D = curl_info(w)
        rows.append((len(w), k, p, D))
        if k == 1: break
        w.append(k)
    return w, rows

if __name__ == "__main__":
    s = [int(ch) for ch in sys.argv[1]]
    w, rows = run(s)
    print("start len", len(s), "tail", len(w) - len(s))
    for m, k, p, D in rows:
        print(m, k, p, D, f"{D/m:.2f}")
