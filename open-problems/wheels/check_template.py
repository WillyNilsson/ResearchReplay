"""Verify the finite 27-vertex template coloring table with exact sets."""
from itertools import combinations

Z = set(range(5))
P = {i: {(i - 1) % 5, (i + 1) % 5} for i in Z}
states = [set(), *({i} for i in Z), *P.values()]
sides = "+-"
X = [(s, j) for s in sides for j in range(len(states))]
V = Z | set(X)
classes = {}
for i in Z:
    classes[f"B{i}"] = P[i] | {(s, j) for s, j in X if i in states[j]}
    for s in sides:
        classes[f"{s}{i}"] = P[i] | {
            (t, j) for t, j in X if t == s and P[i].isdisjoint(states[j])
        }
for s in sides:
    classes[s] = {(t, j) for t, j in X if t == s}
classes["D"] = {1, 3} | {
    (s, j)
    for s, j in X
    if (s == "+" and {1, 3}.isdisjoint(states[j]) and states[j] & {0, 2})
    or (s == "-" and states[j] == {0, 2})
}
classes["E"] = {3} | {("+", j) for j, S in enumerate(states) if 3 not in S}
rows = [
    "B2 +3 -3 B4",
    "+ -0 B1 +2 -2 B3 -4",
    "B0 + - +1 -1 B2 B2 +3 -3 B4",
    "+0 + + -0 - B1 +1 -2 B3 -3 B4 -4 D",
    "B0 +0 + + -0 - B1 +1 -1 B2 -2 B3 -3 B4 -4 E",
    "B0 B1 B2 B3 B4 +0 +1 +2 +3 +4 -0 -1 -2 -3 -4 + + - -",
]


def edge(u, v):
    if u in Z and v in Z:
        return u in P[v]
    if u in Z:
        return u in states[v[1]]
    if v in Z:
        return v in states[u[1]]
    return u[0] != v[0] and states[u[1]].isdisjoint(states[v[1]])


assert len(V) == 27
for label, C in classes.items():
    assert C <= V and all(not edge(u, v) for u, v in combinations(C, 2)), label
for k, row in enumerate(rows, 1):
    names = row.split()
    assert len(names) == (19 * k + 5) // 6
    m = min(sum(v in classes[c] for c in names) for v in V)
    assert m >= k
    print(k, len(names), m, "OK")

