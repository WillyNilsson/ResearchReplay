"""Cross-check Section 9 for five modeled CM isogeny types."""
from itertools import combinations_with_replacement, product
from cmtriple_check import ALL, P, hol

# Types 0,1,2 are the S3 rows. 3 is a rank-two quadratic CM type plus B.
# Type 4 is B' plus two copies of B. The modeled common Galois action is
# Gal(K/Q) x S3 x C2, e.g. by taking a disjoint real quadratic extension.
B = (0,0,0,1,2)
D = (0,0,0,0,1)
E = (3,3,3,2,0)


def degree(row, k, j, perm, flip):
    if row < 3:
        return hol(k,perm[j],row)
    if row == 3 and j < 2:
        return hol(k,j ^ flip,0)
    if row == 4 and j == 0:
        return int(k in (2,4))
    return int(k in (3,4))


def check(rows, xs):
    if sum(k for k, _ in xs) % 5:
        return False
    for b in range(1,5):
        ks = [b*k%5 for k, _ in xs]
        for perm, flip in product(P, (0,1)):
            if sum(ks) != 5*sum(degree(row,k,j,perm,flip)
                              for row,k,(_,j) in zip(rows,ks,xs)):
                return False
    return True


def formula(rows):
    total = 64
    for k,i,j in [(0,1,2),(1,0,2),(2,0,1)]:
        a,b,c = rows[i],rows[j],rows[k]
        hom = E[a]*(a==b) + B[a]*B[b] + D[a]*D[b]
        q = int(a==b==3)*2
        total += 16*hom + 4*q*B[c] + 8*D[c]*B[a]*B[b]
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    results = set()
    for rows in combinations_with_replacement(range(5), 3):
        model = sum(4**sum(k==0 for k,_ in xs)
                    for xs in product(ALL, repeat=3) if check(rows,xs))
        assert model == formula(rows), (rows, model, formula(rows))
        results.add(model)
    print("All 35 unordered triples match the formula of Section 9.")
    print("Primitive dimensions in this model",sorted(results))


if __name__ == "__main__":
    main()
