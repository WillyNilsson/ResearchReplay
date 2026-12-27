"""Finite models for 'Exponential controlled dimension growth'.

Uses Python 3.10+ and its standard library. Run without arguments for
exhaustive and seeded randomized checks, or with a word in TtWw for
the algorithm of Proposition 7. Lower case denotes an inverse.
The checks help audit the construction and do not prove the theorems.
"""

from itertools import product
from random import Random
import sys


def inverse(word):
    return word[::-1].swapcase()


def labels(n, word, z, eta):
    """Simulate the permutation and record the right multiplications."""
    acc = []
    for c in word:
        if c in 'Tt':
            z = (z + (1 if c == 'T' else -1)) % (4*n)
        elif c in 'Ww':
            if z == 0 and eta % 2 == (c == 'w'):
                acc.append((eta >> n) % (1 << n))
            eta ^= 1 << z
        else:
            raise ValueError(f'Bad letter {c!r}')
    return z, eta, acc


def walk(n, p):
    return 'T' * (n-1) + ''.join('TW' if (p >> i) & 1 else 'T'
                                     for i in range(n)) + 't' * (2*n-1)


def witness(n, p):
    w = walk(n, p)
    return w + 'WW' + inverse(w)


def reduce_word(seq):
    stack = []
    for x in seq:
        if stack and x == stack[-1]:
            stack.pop()
        else:
            stack.append(x)
    return stack


def direct_matrix(seq, block):
    """Right multiply by the elementary unitriangular factors in a block.

    Columns are stored as bit sets. Return the resulting matrix and a
    Boolean indicating whether the block is trivial.
    """
    cols = list(map(lambda j: 1 << j, range(len(block)+1)))
    initial = cols.copy()
    for x in seq:
        prev = cols.copy()
        for i, b in enumerate(block):
            if b == x:
                cols[i+1] ^= prev[i]
    return cols, cols == initial


def reduced_sequences(k, m):
    if m == 0:
        yield ()
    else:
        for p in reduced_sequences(k, m-1):
            for x in range(k):
                if not p or x != p[-1]:
                    yield p + (x,)


def matrix_identity(seq, k, M):
    return all(direct_matrix(seq, block)[1]
               for m in range(1, M+1)
               for block in reduced_sequences(k, m))


def add_to_basis(basis, v):
    while v:
        i = v.bit_length() - 1
        if i not in basis:
            basis[i] = v
            return
        v ^= basis[i]


def dp_identity(seq, M):
    """Test all blocks, using spans of embedding vectors over GF(2)."""
    masks = {}
    for j, a in enumerate(seq):
        masks[a] = masks.get(a, 0) | 1 << j
    layer = {a: {v.bit_length()-1: v} for a, v in masks.items()}
    for m in range(1, min(M, len(seq))+1):
        next_layer = {a: {} for a in masks}
        for a, basis in layer.items():
            for v in basis.values():
                if v.bit_count() % 2:
                    return False
                # Running prefix XOR shifted by one slot.
                u = 0
                for j in range(len(seq)):
                    if (v >> j) & 1:
                        u ^= -(1 << (j+1))
                for b in masks:
                    if b != a:
                        add_to_basis(next_layer[b], u & masks[b])
        if not any(next_layer.values()):
            return True
        layer = next_layer
    return True


def fixed_level_identity(n, word, M):
    for z in range(4*n):
        if M >= len(word):
            configs = (0, 1)
        else:
            configs = range(1 << (4*n))
        for eta in configs:
            cursor, bits, seq = labels(n, word, z, eta)
            if cursor != z or bits != eta:
                return False
            if M >= len(word):
                if reduce_word(seq):
                    return False
            elif not dp_identity(seq, M):
                return False
    return True


def explicit_M_capped(n, cap):
    # 4**(2**((40*n)**2) + n + 3) saturated at cap.
    a = (40*n)**2
    if a >= cap.bit_length():
        return cap
    b = 2 * ((1 << a) + n + 3)
    return cap if b >= cap.bit_length() else min(cap, 1 << b)


def word_problem(word):
    """Proposition 7. Returns True for words representing the identity."""
    z = 0
    sums = {}
    for c in word:
        if c in 'Tt':
            z += 1 if c == 'T' else -1
        elif c in 'Ww':
            sums[z] = sums.get(z, 0) + (1 if c == 'W' else -1)
        else:
            raise ValueError(f'Bad letter {c!r}')
    if z or any(e % 4 for e in sums.values()):
        return False
    n = 2
    while n <= len(word):
        if not fixed_level_identity(n, word, explicit_M_capped(n, len(word))):
            return False
        n *= 2
    return True


def check():
    rng = Random(213781295)
    count = 0
    for k, M, smax in [(2, 4, 12), (3, 3, 8), (4, 2, 6)]:
        for s in range(smax+1):
            for seq in product(range(k), repeat=s):
                result = dp_identity(seq, M)
                assert result == matrix_identity(seq, k, M)
                if s <= M:
                    assert result == (not reduce_word(seq))
                count += 1
    print(f'Matrix vs span test passed for {count} sequences.')
    for n in (2, 4, 8, 16):
        for p in range(min(512, 1 << n)):
            w = witness(n, p)
            assert len(w) <= 10*n-2
            assert labels(n, w, 0, 0) == (0, 0, [p])
            z, eta = rng.randrange(4*n), rng.randrange(1 << (4*n))
            a, b, d = labels(n, w*2, z, eta)
            assert (z, eta) == (a, b) and not reduce_word(d)
        # Compare W_0 W_j and W_j W_0 from every initial cursor.
        for j in range(1, n):
            s = 'T'*j + 'W' + 't'*j
            for z in range(4*n):
                for _ in range(12):
                    eta = rng.randrange(1 << (4*n))
                    assert labels(n, 'W'+s, z, eta) == labels(n, s+'W', z, eta)
    print('Witness, involution and commutation checks passed.')
    n = 2
    count = 0
    for m in range(1, 6):
        for seq in reduced_sequences(4, m):
            w = ''.join(witness(n, p) for p in seq)
            a, b, labels_seen = labels(n, w, 0, 0)
            assert a == b == 0 and tuple(labels_seen) == seq
            assert direct_matrix(labels_seen, seq)[0][-1] & 1
            count += 1
    print(f'No relation among {count} reduced witness words at n=2 through length 5.')
    for _ in range(50):
        w = ''.join(rng.choices('TtWw', k=rng.randrange(1, 40)))
        assert word_problem(w+inverse(w))
        assert not word_problem(w+inverse(w)+'T')
    assert word_problem('WWWW')
    assert word_problem('WTWtwTwt')
    # W_2 toggles a remote bit seen by W_0. The total shifts and
    # switch exponents vanish but the element is nontrivial.
    assert not word_problem('WTTWttwTTwtt')
    print('Explicit word problem checks passed.')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        check()
    elif len(sys.argv) == 2:
        print('identity' if word_problem(sys.argv[1]) else 'nonidentity')
    else:
        sys.exit(f'Usage: {sys.argv[0]} [TtWw-word]')
