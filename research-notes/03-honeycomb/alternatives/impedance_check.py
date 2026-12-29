"""Small floating-point tests for impedance.md. Requires Python 3 and NumPy.

Each triple i,j,k indexes one elementary triangle. There is deliberately
no sampling of walks. The search enumerates them all, so larger disks
quickly become impractical. The bound tested here is conjectural.
"""
from cmath import phase
import numpy as np

direction = np.exp(1j*np.pi/3)
rho = 1/(2*np.cos(np.pi/8))


def position(node):
    x, y = node
    return x + direction*y


def corners(i, j, k):
    if k:
        return [(i+1, j+1), (i, j+1), (i+1, j)]
    return [(i, j), (i+1, j), (i, j+1)]


def response(disk):
    faces = [corners(*v) for v in disk]
    adj = {(u, v): k for k, f in enumerate(faces)
           for u, v in zip(f, f[1:] + f[:1])}
    boundary = {u: v for u, v in adj if (v, u) not in adj}
    start = min(boundary)
    nodes = [start]
    while boundary[nodes[-1]] != start:
        nodes.append(boundary[nodes[-1]])
        assert len(nodes) <= len(boundary)
    n = len(nodes)
    assert n == sum((v, u) not in adj for u, v in adj)
    ports = {(u, boundary[u]): j for j, u in enumerate(nodes)}
    centers = [sum(map(position, f))/3 for f in faces]
    H = np.zeros((n, n), dtype=complex)

    def visit(k, incoming, seen, weight):
        f = faces[k]
        seen.add(k)
        for u, v in zip(f, f[1:] + f[:1]):
            if (u, v) == incoming:
                continue
            r = (position(u) + position(v))/2 - centers[k]
            s = centers[k] - sum(map(position, incoming))/2
            factor = rho*np.exp(3j/8*phase(r/s))
            if (v, u) not in adj:
                H[source, ports[u, v]] += weight*factor
            elif adj[v, u] not in seen:
                visit(adj[v, u], (v, u), seen, weight*factor)
        seen.remove(k)

    for entry, source in ports.items():
        visit(adj[entry], entry, set(), 1)
    M = np.eye(n) - H
    assert np.linalg.norm(M - M.conj().T) < 1e-10
    assert np.linalg.norm(M.sum(1)) < 1e-10
    assert np.linalg.eigvalsh(M)[1] > 1e-9
    D = np.eye(n) - np.roll(np.eye(n), -1, axis=0)
    A = D @ np.linalg.pinv(M, hermitian=True, rcond=1e-10) @ D.T
    nodes = nodes[1:] + nodes[:1]
    nodes.extend(sorted(set(x for f in faces for x in f) - set(nodes)))
    G = np.zeros((len(nodes), len(nodes)), dtype=complex)
    v = np.exp(2j*np.pi*np.arange(3)/3)
    for f in faces:
        idx = [nodes.index(u) for u in f]
        G[np.ix_(idx, idx)] += np.outer(v, v.conj())/2
    P = G[:n, :n].copy()
    if n < len(nodes):
        P -= G[:n, n:] @ np.linalg.solve(G[n:, n:], G[n:, :n])
    assert np.linalg.norm(P @ np.conj([position(x) for x in nodes[:n]])) < 1e-9
    F = A - D @ D.T/2
    vals, U = np.linalg.eigh(F)
    assert abs(vals[0]) < 1e-10 and vals[1] > 1e-9
    V = U[:, 1:] / np.sqrt(vals[1:])
    c = 1/np.linalg.eigvalsh(V.conj().T @ P @ V)[-1]
    print(f"{len(faces):3d} triangles, {n:2d} ports, maximum factor {c:.8f}")


def rhombus(m, n):
    return [(i, j, k) for i in range(m) for j in range(n) for k in (0, 1)]


if __name__ == "__main__":
    for disk in [[(0, 0, 0)], rhombus(2, 4), rhombus(4, 4),
                 [v for v in rhombus(4, 4) if min(v[:2]) < 2]]:
        response(disk)
    for r in (1, 2):
        response([v for v in rhombus(2*r, 2*r) if r <= sum(v) < 3*r])
