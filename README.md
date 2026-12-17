# Romanoff's Constant Upper Bound: C_45a < 0.4892559

Pure Python standard-library zero-float exact rational certificate establishing
`C_45a <= 0.489255814287... < 4892559/10000000 = 0.4892559`, improving on
`[NW2026-45a]` (`0.489260965*`) by more than `5.15e-6` and on `[S2026c]`
(`141020067608644857 / 2^58 = 0.489261643729...`) by more than `5.829e-6`.

## Mathematical Method

Starting from Salavatov's pinned `[S2026c]` mod-4 surrogate (`vec_400.txt`,
`atoms_rest400_17.txt.gz`, `kappa.txt`, `result.json`, commit
`bd9add2d05a32980e1ed085638e56b77d14b97b8`), consider the event `E` of
probability `(2/3)(2/5) = 4/15` on which base primes `3` and `5` leave exactly
one surviving residue class modulo `4`.

Inside this surviving class modulo `4`:
1. Prime `331` (`ord_331(2) = 30`) has 15 active phases in the surviving
   parity, equidistributed across the 3 residue classes modulo `12`. Retaining
   its phase modulo `12` before Jensen averaging kills `1/5` of one mod-12
   class instead of `1/15` of their sum, exploiting the strong mod-3 contrast
   induced by base prime `7` (`ord_7(2) = 3`).
2. Prime `673` (`ord_673(2) = 48`) has 12 active phases in the surviving
   mod-4 class, one in each of the 12 residue classes modulo `48`. Retaining
   its phase modulo `48` kills `100%` of one mod-48 class instead of `1/12`
   of their sum.
3. On the disjoint events `(331 active, 673 = 1)` (prob `(15/331)(661/673)`)
   and `(331 = 1, 673 active)` (prob `(316/331)(12/673)`), the remaining 398
   vector units act identically as scalar multipliers. On `(331 active,
   673 active)`, conditional Jensen guarantees a nonnegative gap, so dropping
   it only underestimates the reduction.
4. For any nonnegative class counts `(s_0, ..., s_{m-1})` with sum `S`, the
   pointwise Jensen gap `g(u) = min(1/2, u*(1-f/m)*S) - (1/m)*sum_j min(1/2,
   u*(S - f*s_j))` is nondecreasing for `u <= u*` and nonincreasing for
   `u >= u*` (quasiconcave), so its exact minimum on any closed interval
   `[u_lo, u_hi]` equals `min(g(u_lo), g(u_hi)) >= 0`.

## Verification

Run offline with Python 3.10+ (zero external dependencies):

```bash
python3 -W error verify_c45a.py
```

The verifier checks SHA-256 digests of all four pinned `[S2026c]` files,
rebuilds all 400 exact rational unit laws and the exact mod-12 / mod-48 base
laws from scratch in pure integer arithmetic, computes outward-rounded log-bin
intervals at `G = 32768`, certifies `C_45a < 4892559/10000000 = 0.4892559`,
and rejects all 6/6 planted-error negative controls.
