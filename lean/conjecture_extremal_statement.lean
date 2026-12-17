import Mathlib

/- OPEN CONJECTURE, STATEMENT ONLY, NOT PROVED.
   This file states a conjecture in Lean. The `sorry` at the end is the missing proof: nobody has
   proved this statement. The file is not part of the disproof of Conjecture 19, which is
   `npl_conj19_full_proof.lean` (no `sorry`). The evidence for the conjecture below is
   computational (computer searches), not a proof. -/

/-!
# Most edges of a Hamiltonian graph that is not neighbourhood-prime (open conjecture)

Context: J. Asplund, N. B. Fox, A. Hamm, *New perspectives on neighborhood-prime labelings of
graphs*, arXiv:1804.02473. A *neighbourhood-prime labelling* (NPL) of a graph on `n` vertices is a
bijection `f : V → {1, …, n}` such that for every vertex `v` of degree `> 1` the gcd of the labels of
the neighbours of `v` is `1`; a graph is *neighbourhood-prime* (NP) if it has an NPL.

Known (paper): Theorem 1, a Hamiltonian graph of order `n ≢ 2 (mod 4)` is NP; Lemmas 3 and 4, a
Hamiltonian graph with an odd cycle, or with a chord that closes a cycle of length `≡ 0 (mod 4)` with
a Hamilton cycle, is NP; adding an edge between vertices of degree `≥ 2` preserves NP;
the proof of Proposition 17 shows that a Hamiltonian non-NP graph has at most `n + n(n-6)/8` edges
(Proposition 17 as printed, with `n⌊(n-6)/8⌋`, fails at `n = 10`; see the paper). Conjecture 19 there
(`≤ n + n/3` edges) is false: see `npl_conj19_full_proof.lean`.

Conjecture stated here: a Hamiltonian non-NP graph on `n ≥ 6` vertices has at most
`n + (n² - 36)/32` edges. For `n = 4k+2` this is `n + (k-1)(k+2)/2`, attained by `G_k`
(proved in `npl_conj19_full_proof.lean`); for `n ≢ 2 (mod 4)` it holds vacuously by Theorem 1.

Evidence (computed, not proved: computer searches with Python and SAT/MaxSAT solvers, every
answer "NP" certified by an explicit labelling): the computed maximum is exactly `n + (n² - 36)/32` for `n = 6, 10, 14, 18, 22, 26, 30, 34`
(`6, 12, 19, 27, 36, 46, 57, 69` edges). For `n ≤ 22` all non-NP chord sets were enumerated
outright (922,945 sets at `n = 22`); for `n ≤ 34` via the total-domination characterisation below
plus MaxSAT. See Section 7 of `../paper/main.tex` and `../verify/`.
-/

/-- `f` is a *neighbourhood-prime labelling* of `G`. The bijection `f : V ≃ Fin n` (`n = |V|`) is read
as the labelling `v ↦ (f v).val + 1`, a bijection `V → {1, …, n}`. The condition: every vertex `v`
with `deg v > 1` has `gcd {label u : u ∈ N(v)} = 1`, where `N(v) = G.neighborFinset v` and the gcd is
`Finset.gcd` in `ℕ` (the usual gcd of the finite set of labels). -/
def IsNPLabelling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ v : V, 1 < G.degree v → (G.neighborFinset v).gcd (fun u => (f u).val + 1) = 1

/-- `G` is *neighbourhood-prime*: it has a neighbourhood-prime labelling. -/
def IsNeighborhoodPrime {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V ≃ Fin (Fintype.card V), IsNPLabelling G f

/-- `G` is Hamiltonian, phrased via a cyclic ordering: there is an enumeration
`σ 0, σ 1, …, σ (n-1)` of all `n = |V|` vertices in which cyclically consecutive vertices are adjacent,
`σ i ~ σ ((i + 1) mod n)` for every `i`. For `n ≥ 3` this is equivalent to Mathlib's
`SimpleGraph.IsHamiltonian` (the closed walk `σ 0 → σ 1 → ⋯ → σ (n-1) → σ 0` is a Hamiltonian
cycle, and conversely a Hamiltonian cycle lists every vertex exactly once). The two notions differ
only for `n ≤ 2`, which the theorem below excludes (`n ≥ 6`). -/
def IsHamiltonianOrder {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
    G.Adj (σ i) (σ ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ i.pos⟩)

/-- **Conjectured sharp bound.** A Hamiltonian graph on `n ≥ 6` vertices that is not
neighbourhood-prime has `|E| ≤ n + (n² - 36)/32`, written without division as
`32·|E| + 36 ≤ 32·n + n²`. Equality holds for `G_k`, `n = 4k+2`. This is an open problem; it is not proved here.

Best known proof route (steps 1–2 are in the paper; steps 3–4 are open):
1. If `n ≢ 2 (mod 4)` then `G` is NP (Theorem 1): label the Hamilton cycle `v_1, …, v_n` by
   `f(v_i) = ⌊n/2⌋ + (i+1)/2` for odd `i` and `f(v_i) = i/2` for even `i`; this is a neighbourhood-prime labelling of the
   cycle (see Theorem 1 of the paper for the exact argument), and extra edges never increase a gcd. So `n = 4k+2`.
2. Number the Hamilton cycle `0, 1, …, n-1`. If some chord `{i, j}` has `(j - i) mod n ≢ 1 (mod 4)`,
   then `G` is NP (Lemmas 3 and 4, explicit labellings). So every chord has forward length
   `≡ 1 (mod 4)` (lengths `5, 9, …, n-5`), `G` is bipartite (even/odd vertices, `2k+1` each), and there
   are at most `(2k+1)(k-1)` chords.
3. (Open; verified for `n ≤ 34`.) Such a `G` is NP iff its total domination number is `≤ 2k+1`,
   i.e. iff some `k` vertices of one colour class are adjacent to every vertex of the other class.
   "Only if" is easy: the `2k+1` odd labels must meet every neighbourhood. "If" requires turning a
   total dominating set of size `2k+1` into a full labelling (primes `3, 5, …` as well as `2`).
4. (Open; verified for `n ≤ 34`.) Extremal problem: if neither colour class can be dominated by
   `k` vertices of the other, there are at most `(k-1)(k+2)/2` chords. Reformulation: write the
   even vertex `2a` as `a` and the odd vertex `2b+1` as `b` (`a, b ∈ ℤ/(2k+1)`) and multiply by
   `2⁻¹ = k+1`; then `a` may be joined to `b` exactly when `b - a ∈ {0, 1, …, k}`, the offsets
   `0` and `k` being the cycle edges. In these coordinates `G_k` gives the vertex `a = 0` the full arc
   `{0, …, k}` and the vertex `a = k+1+j` (`0 ≤ j ≤ k-1`) the set `{0, …, j} ∪ {k+1+j}`.
   One possible route avoids step 3 entirely: show directly that more than `(k-1)(k+2)/2` admissible
   chords force a total dominating set of size `2k+1` that extends to an NPL. -/
theorem npl_extremal_upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hH : IsHamiltonianOrder G)
    (hG : ¬ IsNeighborhoodPrime G) :
    32 * G.edgeFinset.card + 36 ≤ 32 * Fintype.card V + Fintype.card V ^ 2 := by
  sorry
