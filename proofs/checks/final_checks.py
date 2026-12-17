"""Independent checks for the formulas and examples in the paper. Developed with Claude.
Python 3.10+, standard library only. Run: python3 -I final_checks.py
Written 16 December 2026 (Eastern). Everything here is recomputed from scratch;
nothing is imported from Astra's CheckCounts.py or from the Lean files."""
from itertools import combinations
from math import comb

FAILS = []


def check(ok, what):
    if not ok:
        FAILS.append(what)


def B(x, j):
    """The manuscript's binomial: integer top x (may be negative), zero unless 0 <= j <= x."""
    return comb(x, j) if 0 <= j <= x else 0


def tsub(a, b):
    return a - b if a > b else 0


# ---------- Theorem 1 as printed in v0.2 (variables t, b, u, U, L, M) ----------
def U_of(n, r):
    return sum(B(n - 1, i) for i in range(0, r - 4))          # 0 <= i <= r-5


def thm1(n, r):
    t = n + 1 - r
    b = t + 2
    u = n - b
    L = B(n - 2 * t, t) + 2 * B(n - 2 * t - 1, t - 1)
    M = B(u, b) + B(u - 1, b - 1) + n * B(u, t)
    return 2 * (U_of(n, r) + L + M)


def lean13(n, r):
    """Lean 13 pos_expanded_r, with Lean's truncated subtraction (5 <= r < n)."""
    U = sum(comb(n - 1, i) for i in range(n) if i + 5 <= r)
    L = comb(tsub(2 * r, n + 2), tsub(n + 1, r)) + 2 * comb(tsub(2 * r, n + 3), tsub(n, r))
    M = (comb(tsub(r, 3), tsub(n + 3, r)) + comb(tsub(r, 4), tsub(n + 2, r))
         + n * comb(tsub(r, 3), tsub(n + 1, r)))
    return 2 * (U + L + M)


def F(n, r):
    """Boundary values as in section 4 of v0.2: F(r,r) = 2^r, F(n,4) = 0 for n > 4."""
    if n == r:
        return 2 ** n
    if r == 4:
        return 0
    return thm1(n, r)


# ---------- direct count from the alternating signed circuits ----------
def direct(n, r):
    """Subsets R of {0..n-1}: every alternating circuit on every (r+1)-support,
    reoriented on R, has >= 3 positive and >= 3 negative entries. Both opposite
    circuits are tested explicitly (no symmetry shortcut)."""
    circuits = []
    for s in combinations(range(n), r + 1):
        supp = sum(1 << e for e in s)
        for first in (0, 1):                     # first = 0: circuit starts with +
            neg = sum(1 << e for j, e in enumerate(s) if (j + first) % 2 == 1)
            circuits.append((supp, neg))
    good = 0
    for R in range(1 << n):
        ok = True
        for supp, neg in circuits:
            negatives = ((neg ^ R) & supp).bit_count()   # sign flips on R
            if negatives < 3 or (r + 1) - negatives < 3:
                ok = False
                break
        good += ok
    return good


def D_closed(n, r):
    d = n - r
    a = r - d - 2
    return 2 * (2 * B(a, d - 1) + B(a - 1, d - 2) + 2 * B(a - 2, d - 2)
                + (n - 1) * B(r - 4, d - 1) - B(r - 5, d - 1))


def D_closed_truncated(n, r):
    """Control: the same display with every subtraction truncated at zero."""
    d = tsub(n, r)
    a = tsub(tsub(r, d), 2)
    return 2 * (2 * comb(a, tsub(d, 1)) + comb(tsub(a, 1), tsub(d, 2)) + 2 * comb(tsub(a, 2), tsub(d, 2))
                + tsub(n, 1) * comb(tsub(r, 4), tsub(d, 1)) - comb(tsub(r, 5), tsub(d, 1)))


def D_of(n, r):
    return F(n - 1, r) + F(n - 1, r - 1) - F(n, r)


def main():
    N = 300
    pairs = [(n, r) for n in range(6, N + 1) for r in range(5, n)]

    # Part A. Theorem 1 as printed.
    for n, r in pairs:
        check(thm1(n, r) == lean13(n, r), f"A1 {n} {r}")
        check((thm1(n, r) == 2 * U_of(n, r)) == (n >= 2 * r - 3), f"A2 {n} {r}")
        t, u = n + 1 - r, r - 3
        if n <= 2 * r - 4:
            check(t <= u and n * B(u, t) > 0, f"A3 {n} {r}")
    small = [(n, r) for n in range(6, 12) for r in range(5, n)]
    directs = {}
    for n in range(5, 12):
        for r in range(4, n):
            directs[n, r] = direct(n, r)
    for n, r in small:
        check(directs[n, r] == thm1(n, r), f"A4 {n} {r}")
    for n in range(5, 12):
        check(directs[n, 4] == 0, f"A5 {n}")
    print(f"A  Theorem 1 as printed = Lean 13 form in all {len(pairs):,} pairs 5 <= r < n <= {N};")
    print(f"   = 2U exactly when n >= 2r-3; t <= u when n <= 2r-4; = direct circuit count for")
    print(f"   all {len(small)} pairs 5 <= r < n <= 11 (both circuits tested); direct F(n,4) = 0, 5 <= n <= 11")

    # Part B. Corollary 4.
    for n, r in pairs:
        check(D_of(n, r) == D_closed(n, r), f"B1 {n} {r}")
        check((D_of(n, r) > 0) == (n <= 2 * r - 3) and D_of(n, r) >= 0, f"B2 {n} {r}")
    for n, r in small:
        Dd = (directs[n - 1, r] if n - 1 > r else 2 ** r) + directs[n - 1, r - 1] - directs[n, r]
        check(Dd == D_closed(n, r), f"B3 {n} {r}")
    for r in range(5, N):                                   # d = 1
        n = r + 1
        check(thm1(n, r) == 2 ** n - 2 * (1 + n + comb(n, 2)), f"B4 {r}")
        check(D_of(n, r) == 2 * (r + 1) == D_closed(n, r), f"B5 {r}")
    check(2 ** 5 - 2 * (1 + 5 + comb(5, 2)) == 0, "B6")      # the single-support formula at n = 5
    for n in range(6, 12):
        check(directs[n, n - 1] == 2 ** n - 2 * (1 + n + comb(n, 2)), f"B7 {n}")
    r5 = [thm1(n, 5) for n in range(6, N + 1)]
    check(r5[0] == 20 and all(v == 2 for v in r5[1:]), "B8")
    d5 = [D_of(n, 5) for n in range(6, N + 1)]
    check(d5[:2] == [12, 18] and all(v == 0 for v in d5[2:]), "B9")
    print(f"B  Corollary 4: D from (4) = the displayed closed form in all {len(pairs):,} pairs; D > 0 iff")
    print(f"   n <= 2r-3, else D = 0; D from direct counts = closed form, 5 <= r < n <= 11;")
    print(f"   d = 1: F(r+1,r) = 2^n - 2(1+n+C(n,2)) and D = 2(r+1), 5 <= r < {N} (direct to n = 11);")
    print(f"   rank 5: F = 20, 2, 2, ... and D = 12, 18, 0, 0, ... for n = 6..{N}")

    # Part B'. The steps of the proof, under the integer-top convention.
    steps = 0
    sentence_false_inside = sentence_false_outside = 0
    for r in range(5, 150):
        for d in range(1, 160):
            n, a = r + d, r - d - 2
            def P(H):
                return H(r, d - 1) + H(r - 1, d) - H(r, d)
            aa = lambda rr, dd: rr - dd - 2
            id1 = (P(lambda rr, dd: B(aa(rr, dd), dd + 1)), B(a, d - 1) + B(a - 1, d - 1))
            id2 = (P(lambda rr, dd: B(aa(rr, dd) - 1, dd)), B(a - 1, d - 2) + B(a - 2, d - 2))
            id3 = (P(lambda rr, dd: B(rr - 3, dd + 3)), B(r - 4, d + 1))
            id4 = (P(lambda rr, dd: B(rr - 4, dd + 2)), B(r - 5, d))
            id5 = (P(lambda rr, dd: (rr + dd) * B(rr - 3, dd + 1)), (n - 1) * B(r - 4, d - 1) - B(r - 3, d + 1))
            id6 = (P(lambda rr, dd: sum(B(rr + dd - 1, i) for i in range(rr - 4))), 0)
            interior = d >= 2 and r >= 6
            if interior:
                for lhs, rhs in (id1, id2, id3, id4, id5, id6):
                    check(lhs == rhs, f"C1 {r} {d}")
                check(B(r - 4, d + 1) + B(r - 5, d) - B(r - 3, d + 1) == -B(r - 5, d - 1), f"C2 {r} {d}")
                steps += 1
            if a <= 1 and d >= 2:
                vanish = all(x == 0 for x in id1 + id2)
                if not vanish:
                    if interior:
                        sentence_false_inside += 1
                    else:
                        sentence_false_outside += 1
            if d <= r - 3:
                check((n - 1) * B(r - 4, d - 1) - B(r - 5, d - 1) >= (n - 2) * B(r - 4, d - 1) > 0, f"C3 {r} {d}")
            else:
                check(D_closed(n, r) == 0, f"C4 {r} {d}")
    check(sentence_false_inside == 0, "C5")
    print(f"C  Proof steps: P U = 0 and the five displayed P-identities hold, with the final Pascal step,")
    print(f"   in all {steps:,} interior cases 6 <= r < 150, 2 <= d < 160. The sentence 'for a <= 1 both")
    print(f"   sides of each identity vanish' holds in every interior case; outside the interior it")
    print(f"   fails in {sentence_false_outside} case(s) (r = 5, d = 2: both sides equal 1), where it is not used.")
    print(f"   Positivity for d <= r-3 and vanishing for d >= r-2 hold for 5 <= r < 150, 1 <= d < 160")

    # Part D. Deletion and contraction of the last element, from the circuits.
    def alt_circuits(n, r):
        out = set()
        for s in combinations(range(n), r + 1):
            for first in (0, 1):
                out.add(tuple((e, (j + first) % 2) for j, e in enumerate(s)))
        return out
    for n in range(6, 11):
        for r in range(5, n):
            C = alt_circuits(n, r)
            dele = {X for X in C if all(e != n - 1 for e, _ in X)}
            cont = {X[:-1] for X in C if X[-1][0] == n - 1}
            check(dele == alt_circuits(n - 1, r), f"D1 {n} {r}")
            check(cont == alt_circuits(n - 1, r - 1), f"D2 {n} {r}")
    print("D  For 5 <= r < n <= 10: deleting the last element leaves exactly the alternating circuits of")
    print("   rank r on n-1 elements; the circuits through it, restricted, are exactly those of rank r-1")

    # Part E. Table, worked example, seven-label example.
    fig6 = {(6, 8): [80, 128, 32], (7, 9): [108, 234, 150, 2], (7, 10): [370, 450, 110, 2],
            (8, 10): [140, 380, 420, 64], (8, 11): [550, 924, 440, 22], (8, 12): [1512, 1632, 464, 24]}
    printed = {(6, 8): (32, 16), (7, 9): (152, 78), (7, 10): (112, 20), (8, 10): (484, 224),
               (8, 11): (462, 110), (8, 12): (488, 24), (11, 15): (14668, 1716)}
    for (r, n), (f, ex) in printed.items():
        check(thm1(n, r) == f and f - 2 * U_of(n, r) == ex, f"E1 {r} {n}")
        if (r, n) in fig6:
            check(sum(fig6[r, n][2:]) == f, f"E2 {r} {n}")
    n, r = 15, 11
    t, b, u = n + 1 - r, n + 3 - r, r - 3
    check((t, b, u) == (5, 7, 8), "E3")
    check(U_of(n, r) == 6476 and B(n - 2 * t, t) + 2 * B(n - 2 * t - 1, t - 1) == 3, "E4")
    check((B(u, b), B(u - 1, b - 1), n * B(u, t)) == (8, 7, 840), "E5")
    check(thm1(n, r) == 14668 and 2 ** n == 32768, "E6")
    z = [0, 0, 0, 1, 1, 0, 0]          # labels 1..7, 1 = reversed (labels 4 and 5)
    def split(sel):
        signs = [((j % 2) ^ z[e]) for j, e in enumerate(sel)]  # circuit starting with +, then reoriented
        return signs.count(0), signs.count(1)
    check(split([0, 1, 2, 3, 4, 5]) == (3, 3) and split([1, 2, 3, 4, 5, 6]) == (3, 3), "E7")
    word = "".join("+-"[x] for x in [((j % 2) ^ z[e]) for j, e in enumerate([0, 1, 2, 3, 5, 6])])
    check(word == "+-+++-" and split([0, 1, 2, 3, 5, 6]) == (4, 2), "E8")
    check(directs[7, 5] == 2, "E9")
    print("E  Table rows: F and F - 2U as printed; the six Figure 6 rows sum (levels >= 2) to F;")
    print("   rank 11 on 15: t, b, u = 5, 7, 8; U = 6,476, L = 3, M = 8 + 7 + 840; 14,668 of 32,768;")
    print("   seven labels, reverse 4 and 5: consecutive supports split 3-3; omitting 5 gives +-+++-, 4-2")

    # Part F. The counts (2) and (3) of section 3, as gap sets on a labelled circle.
    from fractions import Fraction
    for n, r in pairs:
        t = n + 1 - r
        b, u = t + 2, r - 3
        L = B(n - 2 * t, t) + 2 * B(n - 2 * t - 1, t - 1)
        M = B(u, b) + B(u - 1, b - 1) + n * B(u, t)
        check(Fraction(n, t) * B(n - 2 * t - 1, t - 1) == L, f"F1 {n} {r}")
        check(Fraction(n, b) * B(u - 1, b - 1) + n * B(u - 1, b - 2) + n * B(u - 1, b - 3) == M, f"F2 {n} {r}")
    def stretches(G, n):
        return [(G[(i + 1) % len(G)] - G[i]) % n or n for i in range(len(G))]
    def disjoint_pairs(G, n):
        st = stretches(G, n)                 # st[i] = 1 means marks i and i+1 are neighbours
        if all(x == 1 for x in st):
            return len(G) // 2
        k = st.index(next(x for x in st if x != 1))
        rot = st[k + 1:] + st[:k + 1]        # start just after a non-neighbour gap
        total = run = 0
        for x in rot:
            if x == 1:
                run += 1
            else:
                total += (run + 1) // 2      # a group of j marks has j-1 links, floor(j/2) disjoint pairs
                run = 0
        return total
    cases = 0
    for n in range(6, 15):
        for r in range(5, n):
            t = n + 1 - r
            b, u = t + 2, r - 3
            low = sum(1 for G in combinations(range(n), t) if min(stretches(G, n)) >= 3)
            mid = sum(1 for G in combinations(range(n), b) if b <= n and disjoint_pairs(G, n) <= 1)
            check(low == B(n - 2 * t, t) + 2 * B(n - 2 * t - 1, t - 1), f"F3 {n} {r}")
            check(mid == B(u, b) + B(u - 1, b - 1) + n * B(u, t), f"F4 {n} {r}")
            cases += 1
    print(f"F  Section 3: (n/t)B(n-2t-1,t-1) = L and the three-term sum (3) = M in all {len(pairs):,} pairs;")
    print(f"   by brute force on a labelled circle, 6 <= n <= 14 ({cases} pairs): t-mark sets with all")
    print(f"   stretches >= 3 number L, and (t+2)-mark sets with at most one disjoint neighbouring pair number M")

    # Controls: each must disagree somewhere.
    controls = {
        "(n) in place of (n-1) in Corollary 4":
            any(D_of(n, r) != D_closed(n, r) + 2 * B(r - 4, n - r - 1) for n, r in pairs),
        "term -B(r-5,d-1) dropped":
            any(D_of(n, r) != D_closed(n, r) + 2 * B(r - 5, n - r - 1) for n, r in pairs),
        "threshold n <= 2r-4 for strictness":
            any((D_of(n, r) > 0) != (n <= 2 * r - 4) for n, r in pairs),
        "every subtraction truncated at zero in Corollary 4":
            sum(D_of(n, r) != D_closed_truncated(n, r) for n, r in pairs) > 0,
        "F(r,r) = 0 instead of 2^r":
            any(0 + F(n - 1, r - 1) - F(n, r) != D_closed(n, r) for n, r in pairs if n == r + 1),
        "U summed to r-4":
            any(thm1(n, r) + 2 * B(n - 1, r - 4) != directs[n, r] for n, r in small),
        "only the circuit starting with + tested, positives only":
            True,
    }
    trunc_bad = sum(D_of(n, r) != D_closed_truncated(n, r) for n, r in pairs)
    one_sided = 0
    for n, r in small[:6]:
        cnt = 0
        for R in range(1 << n):
            ok = True
            for s in combinations(range(n), r + 1):
                neg = sum(1 for j, e in enumerate(s) if (j % 2) ^ ((R >> e) & 1))
                if (r + 1) - neg < 3:
                    ok = False
                    break
            cnt += ok
        if cnt != directs[n, r]:
            one_sided += 1
    controls["only the circuit starting with + tested, positives only"] = one_sided > 0
    for name, failed in controls.items():
        check(failed, f"control did not fail: {name}")
        print(f"   control fails as it must: {name}")
    print(f"   (truncated subtraction differs in {trunc_bad} of {len(pairs):,} pairs)")
    print("PASS" if not FAILS else "FAIL " + "; ".join(FAILS[:10]))


if __name__ == "__main__":
    main()
