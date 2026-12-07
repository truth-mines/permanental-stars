# Permanental Stars: Direct-Sum Disproof, Transposition-Edge Classification, and Permutation Isolation (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib's `Matrix.permanent` and `doublyStochastic`
resolving four questions about **permanental stars** in the Birkhoff polytope $\Omega_n$ of
$n \times n$ doubly stochastic real matrices.

A matrix $B \in \Omega_n$ is a *permanental star* (`IsPermanentalStar B`) if the permanent is
convex along every chord emanating from $B$ inside $\Omega_n$:
$$
\operatorname{per}((1 - t) B + t A) \le (1 - t)\operatorname{per}(B) + t\operatorname{per}(A)
\qquad \text{for all } A \in \Omega_n \text{ and all } t \in [0, 1].
$$
Write $\mathrm{starSet}(n) = \{B \in \Omega_n : \text{$B$ is a permanental star}\}$,
$S(x) = \begin{pmatrix} x & 1 - x \\ 1 - x & x \end{pmatrix} \in \Omega_2$,
`transpositionEdge x` $= S(x) \oplus [1] \in \Omega_3$, and
`cycleEdge a` $= (1 - a) I_3 + a C \in \Omega_3$ where $C$ is the 3-cycle permutation matrix.

## Headline theorems (`Challenge.lean`)

All four headline theorems are listed separately in `comparator.json` and checked against
`Solution.lean` by Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `PermanentalStars.directSum_disproof` | **Direct-sum disproof and minimality:** Every matrix in $\Omega_1$ and $\Omega_2$ is a star; $I_m$ is a star in every order $m$; and for every $n \ge 3$, $S(19/20) \in \Omega_2$ and $I_{n-2} \in \Omega_{n-2}$ are stars whose direct sum is not a star. In $\Omega_3$, `transpositionEdge (19/20)` and `cycleEdge (1/25)` violate chord convexity at $t = 1/2$ with exact excess $1/200000$. |
| `PermanentalStars.centralBlock_isPermanentalStar` | **Central block star theorem:** $J_2 \oplus [1] = \mathrm{transpositionEdge}(1/2)$ is a non-permutation permanental star in $\Omega_3$ (independently recovering the disproof of Wang's 1979 conjecture). |
| `PermanentalStars.transpositionEdge_classification` | **Sharp $\Omega_3$ transposition-edge classification:** For $x \in [0, 1]$, $S(x) \oplus [1]$ is a permanental star if and only if $x \in \{0, 1\} \cup [1/16, 15/16]$. In particular, $\mathrm{starSet}(3)$ is not convex. |
| `PermanentalStars.topological_isolation` | **Topological isolation for all $n \ge 3$:** Every permutation matrix $\sigma.\mathrm{permMatrix}\;\mathbb{R}$ is an isolated point of $\mathrm{starSet}(n)$, so $\mathrm{starSet}(n)$ is neither preconnected nor connected and is not star-shaped (`StarConvex`) about any of its points. |

## Attribution and scope

- **Wang (1979)** conjectured that for $n \ge 3$, only permutation matrices are permanental stars.
- **Karuppan Chetty and Maria Arulraj (1998)** first refuted Wang's conjecture, claimed in
  Theorem 2.1 that $S(x) \oplus [1]$ is a star for every $x \in [0, 1]$, conjectured direct-sum
  closure of stars (Conjecture 4.1), and formulated a necessary block-form condition
  (Conjecture 4.2).
- **Cheon and Wanless (2005, Conjecture 29′)** stated the block characterization as a
  biconditional (permutation equivalence to a direct sum of an identity block and $2 \times 2$
  doubly stochastic blocks).
- **Maria Arulraj and Somasundaram (2007)** and **Divya and Somasundaram (2022)** investigated
  sufficient conditions for direct sums of stars, listing general direct-sum closure as open for
  orders $n \ge 4$.

In this formalization:
- `directSum_disproof` refutes Karuppan Chetty & Maria Arulraj (1998) Theorem 2.1 and
  Conjecture 4.1, refutes the sufficiency direction of Cheon & Wanless (2005) Conjecture 29′, and
  resolves direct-sum closure negatively for every order $n \ge 3$.
- `centralBlock_isPermanentalStar` gives a self-contained proof that $J_2 \oplus [1]$ is a
  non-permutation star in $\Omega_3$, independently recovering the falsity of Wang's (1979)
  conjecture (originally refuted in 1998).
- **Scope note:** Necessity of the block form in Karuppan Chetty & Maria Arulraj (1998,
  Conjecture 4.2) and the necessity direction of Cheon & Wanless (2005, Conjecture 29′) are
  **not** tested here.

## Proof architecture

1. **Core definitions (`Challenge.lean`, `PermanentalStars/ChallengeDefs.lean`)**: defines
   `IsPermanentalStar`, `starSet`, `blockDiag`, `twoByTwoEdge`, `transpositionEdge`, and
   `cycleEdge` directly over Mathlib with byte-identical headers and core definitions.
2. **Invariance and block direct sums (`PermanentalStars/Defs.lean`)**: proves permutation
   invariance (`isPermanentalStar_submatrix_iff`, `isPermanentalStar_reindex_iff`), permanent
   multiplicativity on direct sums (`permanent_blockDiag`), and the explicit $3 \times 3$ permanent
   expansion (`permanent_fin3`).
3. **Identity star theorem and direct-sum disproof (`PermanentalStars/IdentityAndDirectSum.lean`)**:
   proves that $I_m$ is a star in every order $m$ (`isPermanentalStar_one`) via a finite-sum
   coupling, establishes minimality at orders $1$ and $2$, proves exact midpoint excess
   $1/200000$ (`witness_midpoint_excess`) and outer-interval exclusion $(0, 1/16) \cup (15/16, 1)$
   (`transpositionEdge_not_star_of_outer`), and proves `directSum_disproof`.
4. **Central block star theorem (`PermanentalStars/CentralBlock.lean`)**: introduces affine
   coordinates `(coordV, coordR, coordS, coordH)` on $\Omega_3$, derives the exact cubic chord
   deficit along rays from `transpositionEdge ((1 + c)/2)`, and proves
   `centralBlock_isPermanentalStar`.
5. **Kernel-verified integer Bernstein certificate (`PermanentalStars/BernsteinCert.lean`)**:
   defines denominator-cleared integer-scaled bidegree-$(3, 2)$ Bernstein cells over a
   tetrahedron $\times$ interval, proves soundness of recursive subdivision checking, verifies all
   172 leaves ($4 + 76 + 88 + 4$) / 10,320 nonnegative integer coefficients directly in the Lean
   kernel via `decide` (no `native_decide`, no `decide +kernel`), and exports nonnegativity of
   `endpointPoly` on the three base faces (`a_{0,0} = 0`, `a_{0,1} = 0`, `a_{2,2} = 0`) for
   $c \in [0, 7/8]$.
6. **Sharp transposition-edge classification (`PermanentalStars/EdgeClassification.lean`)**:
   combines Mathlib's Birkhoff theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`),
   simultaneous $(0, 1)$ swap symmetry, boundary ray extension, and `BernsteinCert` to prove
   `transpositionEdge_classification`.
7. **Topological isolation (`PermanentalStars/TopologicalIsolation.lean`)**: develops the
   polynomial expansion `t ↦ (B + t • D).permanent` and proves exact negative second-order
   curvature at $I_n$ for every $k$-cycle direction `cycleDir` ($3 \le k \le n$). While directed
   simple cycle extraction (`exists_pos_directed_cycle`) applies to every
   $B \in \Omega_n \setminus \{I_n\}$ throughout the Birkhoff polytope, the negative-curvature
   disqualification works inside an open neighborhood $U = U_{\mathrm{diag}} \cap U_{\mathrm{curv}}$
   of $I_n$ where all diagonal entries $B_{ii}$ are strictly positive and the quadratic curvature
   coefficients for all finitely many cycle directions remain strictly negative by continuity. For
   any $B \in U \setminus \{I_n\}$, a supported cycle of length $k \ge 3$ directly supplies the
   feasible negative-curvature direction `cycleDir`, whereas a supported $2$-cycle $\{v_0, v_1\}$
   is extended by a third vertex $w \notin \{v_0, v_1\}$ (using $n \ge 3$) and uses the
   sign-reversed three-vertex direction `-cycleDir`. Permutation invariance then transfers
   isolation from $I_n$ to every permutation matrix, proving `topological_isolation` for every
   $n \ge 3$.

## Module layout

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `PermanentalStars/ChallengeDefs.lean` — shared core definitions, byte-identical with
  `Challenge.lean`.
- `PermanentalStars/Defs.lean` — permutation invariance, `permanent_blockDiag`, and $3 \times 3$
  matrix lemmas.
- `PermanentalStars/IdentityAndDirectSum.lean` — all-order identity star theorem, order-1/2
  minimality, outer-interval exclusion, and `directSum_disproof`.
- `PermanentalStars/CentralBlock.lean` — $\Omega_3$ affine coordinates, ray chord-deficit formula,
  and `centralBlock_isPermanentalStar`.
- `PermanentalStars/BernsteinCert.lean` — private integer Bernstein subdivision checker and
  kernel-checked 172-leaf face certificates.
- `PermanentalStars/EdgeClassification.lean` — Birkhoff face reduction and
  `transpositionEdge_classification`.
- `PermanentalStars/TopologicalIsolation.lean` — cycle-curvature isolation proof and
  `topological_isolation`.
- `PermanentalStars.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Lean's kernel (`v4.35.0`) and Palomar Comparator verify that the four theorem declarations in
`Solution.lean` match `Challenge.lean` using only the three standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero
`native_decide`. Separate automated literature searches, citation checks, and statement-fidelity
audits are external checks and are not verified by Lean's kernel.

## References

- E. T. H. Wang, *When is the Permanent Function Convex on the Set of Doubly Stochastic
  Matrices?*, American Mathematical Monthly 86 (1979), 119–121,
  [DOI:10.1080/00029890.1979.11994748](https://doi.org/10.1080/00029890.1979.11994748).
- C. S. Karuppan Chetty and S. Maria Arulraj, *Falsity of Wang's conjecture on stars*, Linear
  Algebra and its Applications 277 (1998), 49–56,
  [DOI:10.1016/S0024-3795(97)10036-2](https://doi.org/10.1016/S0024-3795%2897%2910036-2).
- G.-S. Cheon and I. M. Wanless, *An update on Minc's survey of open problems involving
  permanents*, Linear Algebra and its Applications 403 (2005), 314–342,
  [DOI:10.1016/j.laa.2005.02.030](https://doi.org/10.1016/j.laa.2005.02.030).
- S. Maria Arulraj and K. Somasundaram, *Star Matrices: Properties and Conjectures*, Applied
  Mathematics E-Notes 7 (2007), 42–49.
- K. U. Divya and K. Somasundaram, *Direct sum of star matrices*, Journal of Analysis and
  Applications 20 (2022), 69–80.

## License

MIT License (see `LICENSE`).
