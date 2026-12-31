"""Finite exterior signs underlying the group lift and the index. No K-theory is certified."""
from itertools import combinations


def sign(sequence):
    return (-1) ** sum(a > b for j, a in enumerate(sequence) for b in sequence[j + 1:])


def run(g):
    basis = tuple(range(g))
    checks = count = 0
    for p in range(g + 1):
        for I in combinations(basis, p):
            for J in combinations(basis, p):
                K = tuple(i for i in basis if i not in J)
                eps = sign(J + K)
                # Reorder the Laurent symbols, then collect dx factors of the paired slots.
                slot = {j: i for i, j in zip(I, J)}
                slot.update({j: g+j for j in K})
                order = I + tuple(g+j for j in K)
                perm = tuple(order.index(slot[j]) for j in basis)
                result = tuple(v for i, j in zip(I, J) for v in (i, g+j))
                assert eps * sign(perm) * sign(result) == (-1)**(p*(p-1)//2)
                count += 1
                # A single matrix entry in the Lie bracket, compared with dx_i -> dy_j.
                for r, i in enumerate(I):
                    for s, j in enumerate(K):
                        lie = eps * (-1)**(r+p+s+2)
                        letters = I[:r] + (g+j,) + I[r+1:] + tuple(g+k for k in J)
                        complement = K[:s]+K[s+1:]
                        shear = sign(letters)*sign(tuple(sorted(J+(j,))) + complement)
                        assert lie * shear == (-1)**(p+1)
                        checks += 1
    print(f"g={g}   index terms={count}   bracket terms={checks}")


if __name__ == "__main__":
    for g in range(1, 9):
        run(g)
