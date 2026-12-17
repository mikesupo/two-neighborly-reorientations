"""Circuit cross-check: 2-neighborly reorientations of C_r(n) from a realization, by brute force.

Claude (Anthropic) for Michael S. Moniz (S.A.I.L.), 16 December 2026 (Eastern). Python 3.10+,
standard library only. Run:  python3 -I check_circuits.py      (about one minute)

Nothing here uses the Lean files. The circuits are not assumed to alternate: they are computed
from the points v_i = (1, i, i^2, ..., i^(r-1)), i = 1..n (a cyclic polytope), as the sign
vectors of the linear dependencies on (r+1)-subsets (Cramer's rule with exact integer
determinants). Elements are 0..n-1 (element e here is e+1 in [1]); a subset R is a mask of n
bits, bit e set iff e in R; the sign word is + (1) off R and - (0) on R, as in QuillCircuits.

Part A. Circuits from the realization alternate along the order, both signs (n <= 10).
Part B. For 5 <= r < n <= 10: k-neighborly by the definition (k = 2: more than 2 positive and
        more than 2 negative elements in every reoriented circuit), counted over all 2^n masks:
        equal to the Lean 13 r-form, and mask by mask equal to PosCond of the sign word
        (every selection of r+1 positions at Hamming distance >= 3 from both alternating words).
        Complements: R is 2-neighborly iff its complement is; both are counted.
Part C. The five values that Lean 14 computes in the kernel straight from the circuits:
        c_5(6) = 20, c_6(8) = 32, c_7(9) = 152, c_7(10) = 112, c_8(10) = 484; and c_11(15) = 14668
        from the formula.
Controls (each must disagree with the formula somewhere): one sign of each circuit with only
        |X+| > 2 tested (one sign with both tests is NOT a control: it gives the same count);
        >= 2 in place of > 2; consecutive supports only; supports of size r (rank r-1);
        all signs + (not alternating); sign word read with the opposite convention but only one
        alternating word in the test.
"""
import sys
from itertools import combinations
from math import comb

FAIL = []
def check(ok, msg):
    if not ok:
        FAIL.append(msg)
        print("  MISMATCH:", msg)

def det(M):
    """Exact integer determinant (Bareiss)."""
    M = [row[:] for row in M]
    n, sign, prev = len(M), 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if p is None:
                return 0
            M[k], M[p] = M[p], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

def circuits_realized(n, r):
    """Sign vectors of the dependencies on (r+1)-subsets of v_1..v_n in R^r; both signs."""
    V = [[(i + 1) ** p for p in range(r)] for i in range(n)]
    out = []
    for S in combinations(range(n), r + 1):
        lam = []
        for j in range(r + 1):
            rest = [V[S[t]] for t in range(r + 1) if t != j]
            lam.append((-1) ** j * det([list(col) for col in zip(*rest)]))
        assert all(x != 0 for x in lam)
        # check the dependency: sum lam_j v_{S_j} = 0
        assert all(sum(lam[j] * V[S[j]][p] for j in range(r + 1)) == 0 for p in range(r))
        X = tuple((S[j], lam[j] > 0) for j in range(r + 1))
        out.append(X)
        out.append(tuple((e, not s) for e, s in X))
    return out

def reorient(mask, X):
    return [(e, s != bool(mask >> e & 1)) for e, s in X]

def neighborly(mask, circs, k, strict=True):
    for X in circs:
        Y = reorient(mask, X)
        p = sum(1 for _, s in Y if s)
        q = len(Y) - p
        if strict and not (p > k and q > k):
            return False
        if not strict and not (p >= k and q >= k):
            return False
    return True

def sign_word(mask, n):
    return [0 if mask >> e & 1 else 1 for e in range(n)]

def pos_cond(z, r, which=(0, 1)):
    n = len(z)
    for sel in combinations(range(n), r + 1):
        v = [z[i] for i in sel]
        for b in which:
            alt = [(b + j) % 2 for j in range(r + 1)]
            if sum(x != y for x, y in zip(v, alt)) < 3:
                return False
    return True

def tsub(a, b):
    return a - b if a > b else 0

def r_form(n, r):
    """Lean 13, pos_expanded_r (= Lean 14, neighborly_expanded_r), natural subtraction."""
    U = sum(comb(n - 1, i) for i in range(n) if i + 5 <= r)
    L = comb(tsub(2 * r, n + 2), tsub(n + 1, r)) + 2 * comb(tsub(2 * r, n + 3), tsub(n, r))
    M = (comb(tsub(r, 3), tsub(n + 3, r)) + comb(tsub(r, 4), tsub(n + 2, r))
         + n * comb(tsub(r, 3), tsub(n + 1, r)))
    return 2 * (U + L + M)

print("Part A. Circuits of the realization")
CIRC = {}
nA = 0
for n in range(2, 11):
    for r in range(1, n):
        cs = circuits_realized(n, r)
        CIRC[(n, r)] = cs
        for X in cs:
            signs = [s for _, s in X]
            check(all(signs[j] != signs[j + 1] for j in range(len(signs) - 1)), f"A alternation {n} {r}")
        check(len(cs) == 2 * comb(n, r + 1), f"A number {n} {r}")
        nA += len(cs)
print(f"  {nA:,} signed circuits for 1 <= r < n <= 10, from exact determinants: every one alternates")
print("  along the order, and each support carries exactly the two opposite sign vectors")

print("Part B. 2-neighborly reorientations by the definition, every mask")
rows = []
pointwise = 0
for n in range(6, 11):
    for r in range(5, n):
        cs = CIRC[(n, r)]
        good = [m for m in range(1 << n) if neighborly(m, cs, 2)]
        check(len(good) == r_form(n, r), f"B count {n} {r}")
        gs = set(good)
        for m in range(1 << n):
            check((m in gs) == pos_cond(sign_word(m, n), r), f"B pointwise {n} {r} {m}")
            check((m in gs) == (((1 << n) - 1 - m) in gs), f"B complement {n} {r} {m}")
            pointwise += 1
        rows.append((n, r, len(good)))
print(f"  {len(rows)} pairs 5 <= r < n <= 10: count by the definition = formula in every pair")
print(f"  {pointwise:,} (n, r, mask) cases: 2-neighborly <-> PosCond of the sign word; and <-> for the")
print("  complement mask (complements are both counted)")
print("  n r count: " + ", ".join(f"({n},{r}) {c}" for n, r, c in rows))

print("Part C. The values Lean 14 proves")
direct = {(6, 5): 20, (8, 6): 32, (9, 7): 152, (10, 7): 112, (10, 8): 484}
for (n, r), v in direct.items():
    got = sum(1 for m in range(1 << n) if neighborly(m, CIRC[(n, r)], 2))
    check(got == v == r_form(n, r), f"C {n} {r}")
print("  definition = formula = Lean value: c_5(6,2) = 20, c_6(8,2) = 32, c_7(9,2) = 152,")
print("  c_7(10,2) = 112, c_8(10,2) = 484")
check(r_form(15, 11) == 14668, "C 15 11")
print(f"  formula: c_11(15,2) = {r_form(15, 11):,}")
check(all(r_form(r + 1, r) == 2 ** (r + 1) - 2 * (1 + (r + 1) + comb(r + 1, 2)) for r in range(5, 60)),
      "C n = r+1")
print("  n = r+1: formula = 2^n - 2(1 + n + C(n,2)), 5 <= r < 60")

print("Controls (each must disagree with the formula somewhere)")
def control(name, f):
    bad = [(n, r) for n in range(6, 10) for r in range(5, n) if f(n, r) != r_form(n, r)]
    print(f"  {name}: {'disagrees at ' + str(bad[:3]) if bad else 'AGREES (control failed)'}")
    check(bad != [], "control " + name)
# Not a control: one sign per support gives the same count, because the test (more than k of
# each sign) is symmetric under negation (Lean: pos_neg_swap, circuit_neg). Shown, not counted.
one = all(sum(1 for m in range(1 << n) if neighborly(m, CIRC[(n, r)][0::2], 2)) == r_form(n, r)
          for n in range(6, 10) for r in range(5, n))
check(one, "one sign suffices")
print("  (not a control) one sign of each circuit only: same count, as negation symmetry says")
def pos_only(mask, circs, k):
    return all(sum(1 for _, s in reorient(mask, X) if s) > k for X in circs)
control("one sign of each circuit and only |X+| > 2 tested",
        lambda n, r: sum(1 for m in range(1 << n) if pos_only(m, CIRC[(n, r)][0::2], 2)))
control(">= 2 in place of > 2",
        lambda n, r: sum(1 for m in range(1 << n) if neighborly(m, CIRC[(n, r)], 2, strict=False)))
control("consecutive supports only",
        lambda n, r: sum(1 for m in range(1 << n) if neighborly(
            m, [X for X in CIRC[(n, r)] if X[-1][0] - X[0][0] == r], 2)))
control("supports of size r (rank r-1)",
        lambda n, r: sum(1 for m in range(1 << n) if neighborly(m, CIRC[(n, r - 1)], 2)))
control("all signs + (not alternating)",
        lambda n, r: sum(1 for m in range(1 << n) if neighborly(
            m, [tuple((e, True) for e, _ in X) for X in CIRC[(n, r)][0::2]]
               + [tuple((e, False) for e, _ in X) for X in CIRC[(n, r)][0::2]], 2)))
control("PosCond with one alternating word only",
        lambda n, r: sum(1 for m in range(1 << n) if pos_cond(sign_word(m, n), r, which=(0,))))

print()
if FAIL:
    print(f"FAIL ({len(FAIL)} mismatches)")
    sys.exit(1)
print("PASS")
