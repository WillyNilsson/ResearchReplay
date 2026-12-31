# All shortest plays in Dudeney’s Kennel Puzzle

[Read the three-page paper](kennel.pdf) or [inspect the LaTeX source](kennel.tex).

The [October 2026 audit](https://github.com/zach7036/dudeney-audited/blob/dee617c398acfb4d13276638353457d3b1b249a9/audit/p344.json) by zach7036 with Claude established the minimum of 46. It explicitly left open whether another target also takes 46 moves.

**Exactly one other target does.** Of the 164 ordered ways to arrange the dogs in a knight’s path in the top four rows, exactly two can be reached in 46 moves. The dogs move one at a time through doorways between cells sharing a side. Knight moves describe the final arrangement only.

| Final arrangement | Shortest plays |
| --- | ---: |
| A | 2,035,812,541,024,002 |
| B, Dudeney’s arrangement | 12,239,768,965,071 |
| All other arrangements combined | 0 at length 46 |
| Total | 2,048,052,309,989,073 |

A play lists the moving dog and its destination at each step. No symmetries are identified. The two paths even differ as geometric paths up to reversal and symmetry of the rectangle. They have 10 and 8 links respectively with row displacement two.

## Reproduce the result

From this directory, replay both 46-move plans in Python 3.8 or later.

```sh
python3 witnesses.py
```

Run the lower-bound search and the per-target count with a C++17 compiler. The script compiles into a temporary directory, runs the programs locally and checks their full output against the accompanying text files. Set `CXX` to a GCC or Clang C++ compiler with unsigned 128-bit integers if `c++` is unsuitable.

```sh
python3 verify.py
```

Two extra checks run a backward count and a separate search from both ends. Allow several minutes per check and about 3 GB of available memory.

```sh
python3 verify.py --all
```

No network connections or extra Python packages are needed. To build the paper with a TeX Live installation that includes TikZ, use `latexmk -pdf kennel.tex`.

## What the searches check

* [reverse.cpp](reverse.cpp) generates the knight paths and rules out all solutions of length at most 44. Every successful play has even length. It searches from all candidate targets at once and uses only the sum of the dogs’ grid distances from home as a lower bound. The [full layer counts](reverse.txt) total 9,808,478. Only one state remains at depth 42. Dogs 13 and 18 have exchanged places and every other dog is home. Every legal next move increases the grid-distance sum.
* [count.cpp](count.cpp) works forward separately for every target whose initial distance is at most 46. It sharpens the distance bound by counting dogs that must leave and reenter their target row or column. Its integer sums are checked for overflow. The [output](count.txt) orders the targets by initial distance and then by the list of positions of dogs 1 through 20. The only reachable targets at the optimum are numbers 1 and 5 in this order.
* [reverse-count.cpp](reverse-count.cpp) runs the reverse search with budget 46, without the row and column bound. The three counts in [its output](reverse-count.txt) correspond to A, B and all other targets. The program performs saturating unsigned addition. The final counts lie strictly below the cap, so they are exact. Both reverse programs use standard C++17 and can be compiled directly without 128-bit integer support.

* [meet.cpp](meet.cpp) independently enumerates exact-length walks from both ends with no restriction on revisiting states. For budget `b` equal to 44 or 46 it keeps each half-walk of length `b/2` that passes the distance test to the opposite end at every step. Every full walk passes those tests. Conversely, joining any two retained half-walks at the same board gives such a full walk. Multiply the counts at each common board and sum. The [output](meet.txt) shows no meetings at 44, which rules out shorter even plays by padding with a move and its inverse. At 46 the searches meet on 15 boards for A, 14 for B, and none for any other target. The products reproduce both exact counts. Arithmetic saturates at the largest unsigned 64-bit integer and the program checks that each total stays below that ceiling.

All programs use equality of full configurations. Hash collisions do not identify two different states.

## History and scope

Donald Knuth’s [index of Dudeney’s Weekly Dispatch columns](https://cs.stanford.edu/~knuth/dudeney-twd.txt) records P399 on 8 September 1901, S399 on 22 September, and the concordance `AM344 = P399`. The primary source for the rules here is Dudeney’s 1917 book *Amusements in Mathematics*, [question 344 on page 105](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm#X_344_THE_KENNEL_PUZZLE) and [answer on page 231](https://www.gutenberg.org/files/16713/16713-h/16713-h.htm#X_344_THE_KENNEL_PUZZLEa). Vamshi Jandhyala’s [online retelling, chapter 17](https://vamshij.com/books/amusements/read/17#the-kennel-puzzle), [revised 27 December 2026](https://vamshij.com/books/amusements), explicitly leaves the minimum open.

Research draft by Willy Nilsson with substantial AI assistance. The work has no independent peer review or formal verification. No priority claim is made.
