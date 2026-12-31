"""Replay two optimal plans for H. E. Dudeney, The Kennel Puzzle (1917, no. 344).

A token d-k means dog d goes to kennel k, numbered in reading order.
B is Dudeney's published plan. A reaches the other optimal arrangement.
No external libraries or network access are needed. Run with python3 witnesses.py.
"""

PLANS = {
    'A': '''
        16-21 17-16 12-17 7-12 16-22 16-23 8-7 3-8 2-3 12-22 7-17 12-21
        20-25 15-20 10-15 9-10 4-9 5-4 9-5 4-10 14-9 13-14 18-13 18-12
        3-13 2-8 5-3 14-4 3-18 2-13 8-8 18-7 18-2 11-12 11-7 17-11
        2-12 13-13 19-14 19-9 10-14 15-15 12-16 3-19 16-18 20-20
    ''',
    'B': '''
        16-21 16-22 16-23 17-16 12-17 12-22 12-21 7-12 7-17 7-22 11-12 11-17
        2-7 2-12 6-11 8-7 8-6 13-8 18-13 11-18 2-17 18-12 18-7 18-2
        13-7 3-8 3-13 4-3 4-8 9-4 9-3 14-9 14-4 19-14 19-9 3-14
        3-19 6-12 6-13 6-14 17-11 12-16 2-12 7-17 11-13 16-18
    ''',
}


def steps(u, v):
    a, b = divmod(u - 1, 5)
    c, d = divmod(v - 1, 5)
    return abs(a - c), abs(b - d)


def check(plan):
    p = list(range(1, 21))
    tokens = plan.split()
    if len(tokens) != 46:
        raise ValueError('incorrect length')
    for t, token in enumerate(tokens, 1):
        dog, to = map(int, token.split('-'))
        if not (1 <= dog <= 20 and 1 <= to <= 25) or to in p:
            raise ValueError(f'illegal move {t}: {token}')
        if sum(steps(p[dog - 1], to)) != 1:
            raise ValueError(f'not a doorway move {t}: {token}')
        p[dog - 1] = to
    if sorted(p) != list(range(1, 21)):
        raise ValueError('the bottom row is not empty')
    links = [steps(a, b) for a, b in zip(p, p[1:])]
    if not all(sorted(link) == [1, 2] for link in links):
        raise ValueError('not a knight string')
    print(f'{len(tokens)} moves, {links.count((2, 1))} links spanning two rows')
    print('dog positions', *p)
    for row in range(4):
        print(' '.join(f'{p.index(5*row + col) + 1:2}' for col in range(1, 6)))


if __name__ == '__main__':
    for name, plan in PLANS.items():
        print(name)
        check(plan)
