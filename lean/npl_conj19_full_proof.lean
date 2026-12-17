import Mathlib

/- Formal proof, in Lean 4 with Mathlib, that Conjecture 19 of Asplund, Fox and Hamm
   (arXiv:1804.02473) is false. This one file contains the definitions, all helper lemmas and
   proofs, and the main theorem `npl_conj19_false` at the end. It contains no `sorry`, no
   `native_decide` and no `axiom` declarations. The Lean version, the Mathlib commit, the
   `#print axioms` output and the SHA-256 of this file are recorded in VERIFICATION.txt. -/


/-!
# Conjecture 19 of Asplund–Fox–Hamm is false

Source: J. Asplund, N. B. Fox, A. Hamm, *New perspectives on neighborhood-prime labelings of
graphs*, arXiv:1804.02473, Conjecture 19: "A Hamiltonian graph with more than `n + n/3` edges is
neighborhood-prime."

A *neighbourhood-prime labelling* (NPL) of a graph on `n` vertices is a bijection
`f : V → {1, …, n}` such that for every vertex `v` of degree `> 1` the gcd of the labels of the
neighbours of `v` is `1`; a graph is *neighbourhood-prime* (NP) if it has an NPL.

We state the negation of Conjecture 19 in a strong form: for every `k ≥ 3` there is a Hamiltonian
graph on `n = 4k+2` vertices with `3·|E| > 4·n` (that is, `|E| > n + n/3`) that is not NP.

Intended witness: `Gk k` below, the cycle `0 ~ 1 ~ ⋯ ~ n-1 ~ 0` plus the chords `{0, 4i+1}`
(`1 ≤ i ≤ k-1`) and `{4i+1, 4j+2}` (`0 ≤ i < j ≤ k-1`). It has `n + (k-1)(k+2)/2` edges, which
exceeds `n + n/3` exactly when `k ≥ 3`. Proof sketch:
* Hamiltonian: the identity order `0, 1, …, n-1` (section `NPL_Gk_ham_edges` below).
* Edge count: count the three edge families (section `NPL_Gk_ham_edges` below).
* Not NP (section `NPL_Gk_not_np` below): every edge joins an even and an odd vertex; the
  reflection `v ↦ 1 - v (mod n)` is an automorphism swapping the two colour classes; no `k` even
  vertices are adjacent to all odd vertices. Hence every set meeting all neighbourhoods has at least
  `2k+2` vertices, but an NPL puts the `2k+1` odd labels on such a set (a neighbourhood containing
  only even labels has gcd `≥ 2`; all degrees are `≥ 2`).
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
only for `n ≤ 2`: here `K₂` and the empty graph count as Hamiltonian and the one-vertex graph does
not; this is irrelevant below, where `n = 4k+2 ≥ 14`. -/
def IsHamiltonianOrder {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
    G.Adj (σ i) (σ ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ i.pos⟩)

/-- The intended counterexample `G_k` on the vertex set `Fin n`, `n = 4k+2`: the `n`-cycle
`{i, i+1 mod n}` together with the chords `{0, 4i+1}` (`1 ≤ i ≤ k-1`) and `{4i+1, 4j+2}`
(`0 ≤ i < j ≤ k-1`). In the defining relation the second clause `a = 0, b ≡ 1 (mod 4)` also produces
the cycle edges `{0, 1}` and `{0, 4k+1}`, and the third clause `a ≡ 1, b ≡ 2 (mod 4), a < b` with
`b = a + 1` produces the cycle edges `{4i+1, 4i+2}`; otherwise it is exactly the chord list above.
`fromRel` symmetrises the relation and removes loops. -/
def Gk (k : ℕ) : SimpleGraph (Fin (4 * k + 2)) :=
  SimpleGraph.fromRel fun a b =>
    (a.val + 1) % (4 * k + 2) = b.val ∨ (a.val = 0 ∧ b.val % 4 = 1) ∨
      (a.val % 4 = 1 ∧ b.val % 4 = 2 ∧ a.val < b.val)

instance (k : ℕ) : DecidableRel (Gk k).Adj := fun a b =>
  decidable_of_iff' _ (SimpleGraph.fromRel_adj _ a b)

/-! ## `Gk_not_neighborhoodPrime`: `G_k` is not neighbourhood-prime (`k ≥ 2`) -/
section NPL_Gk_not_np

/- `Gk_not_neighborhoodPrime_adj` needs more than Lean's default limit of 200000 heartbeats, so
   the limit is raised to 1000000 for this section only. This changes only how long Lean may work
   on an elaboration step, not what it accepts. -/
set_option maxHeartbeats 1000000

section
theorem Gk_not_neighborhoodPrime_adj_key (k x y : ℕ) (hx : x < 4 * k + 2) (hy : y < 4 * k + 2) :
    ((x + 1) % (4 * k + 2) = y) ↔ (y = x + 1 ∨ (x = 4 * k + 1 ∧ y = 0)) := by
  by_cases h : x + 1 < 4 * k + 2
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h2 : x + 1 = 4 * k + 2 := by omega
    rw [h2, Nat.mod_self]; omega

theorem Gk_not_neighborhoodPrime_adj (k : ℕ) (a b : Fin (4 * k + 2)) : (Gk k).Adj a b ↔ (a.val ≠ b.val ∧ ((b.val = a.val + 1 ∨ (a.val = 4 * k + 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val % 4 = 1) ∨ (a.val % 4 = 1 ∧ b.val % 4 = 2 ∧ a.val < b.val)) ∨ (a.val = b.val + 1 ∨ (b.val = 4 * k + 1 ∧ a.val = 0) ∨ (b.val = 0 ∧ a.val % 4 = 1) ∨ (b.val % 4 = 1 ∧ a.val % 4 = 2 ∧ b.val < a.val)))) := by
  simp only [Gk, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  simp only [Gk_not_neighborhoodPrime_adj_key k _ _ a.isLt b.isLt,
    Gk_not_neighborhoodPrime_adj_key k _ _ b.isLt a.isLt]
  constructor <;> intro h <;> omega
end

section
theorem Gk_not_neighborhoodPrime_degree (k : ℕ) (hk : 1 ≤ k) (v : Fin (4 * k + 2)) : 1 < (Gk k).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_lt_card]
  obtain ⟨n, hn⟩ := v
  have mem : ∀ (m : ℕ) (hm : m < 4 * k + 2),
      (n ≠ m ∧ ((m = n + 1 ∨ (n = 4 * k + 1 ∧ m = 0) ∨ (n = 0 ∧ m % 4 = 1) ∨
        (n % 4 = 1 ∧ m % 4 = 2 ∧ n < m)) ∨ (n = m + 1 ∨ (m = 4 * k + 1 ∧ n = 0) ∨
        (m = 0 ∧ n % 4 = 1) ∨ (m % 4 = 1 ∧ n % 4 = 2 ∧ m < n)))) →
      (⟨m, hm⟩ : Fin (4 * k + 2)) ∈ (Gk k).neighborFinset ⟨n, hn⟩ := by
    intro m hm h
    rw [SimpleGraph.mem_neighborFinset, Gk_not_neighborhoodPrime_adj]
    exact h
  by_cases h0 : n = 0
  · refine ⟨⟨1, by omega⟩, mem 1 _ (by omega), ⟨4*k+1, by omega⟩, mem (4*k+1) _ (by omega), ?_⟩
    intro h
    injection h with h
    omega
  by_cases h1 : n = 4 * k + 1
  · refine ⟨⟨0, by omega⟩, mem 0 _ (by omega), ⟨4*k, by omega⟩, mem (4*k) _ (by omega), ?_⟩
    intro h
    injection h with h
    omega
  · refine ⟨⟨n - 1, by omega⟩, mem (n-1) _ (by omega), ⟨n + 1, by omega⟩, mem (n+1) _ (by omega), ?_⟩
    intro h
    injection h with h
    omega
end

section
theorem Gk_not_neighborhoodPrime_dom (k : ℕ) (hk : 1 ≤ k) (f : Fin (4 * k + 2) ≃ Fin (Fintype.card (Fin (4 * k + 2)))) (hf : IsNPLabelling (Gk k) f) (v : Fin (4 * k + 2)) : ∃ u : Fin (4 * k + 2), (Gk k).Adj v u ∧ Even (f u).val := by
  by_contra h
  simp only [not_exists, not_and] at h
  have h1 : Finset.gcd ((Gk k).neighborFinset v) (fun u => (f u).val + 1) = 1 :=
    hf v (Gk_not_neighborhoodPrime_degree k hk v)
  have h2 : (2 : ℕ) ∣ Finset.gcd ((Gk k).neighborFinset v) (fun u => (f u).val + 1) := by
    apply Finset.dvd_gcd
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have ho := Nat.not_even_iff_odd.mp (h u hu)
    obtain ⟨r, hr⟩ := ho
    exact ⟨r + 1, by omega⟩
  rw [h1] at h2
  omega
end

section
theorem Gk_not_neighborhoodPrime_evens (t : ℕ) : ∑ x ∈ Finset.range (2 * t), (if Even x then (1 : ℕ) else 0) = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : Even (2 * t) := even_two_mul t
    have h2 : ¬ Even (2 * t + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr h1
    simp [h1, h2]
end

section
theorem Gk_not_neighborhoodPrime_count (k : ℕ) (f : Fin (4 * k + 2) ≃ Fin (Fintype.card (Fin (4 * k + 2)))) (g : ℕ → ℕ) (hg : ∀ x (h : x < 4 * k + 2), g x = if Even (f ⟨x, h⟩).val then 1 else 0) : ∑ x ∈ Finset.range (4 * k + 2), g x = 2 * k + 1 := by
  rw [Finset.sum_range]
  have h1 : ∀ i : Fin (4*k+2), g i =
      (fun w : Fin (Fintype.card (Fin (4*k+2))) => if Even w.val then (1:ℕ) else 0) (f i) :=
    fun i => hg i i.isLt
  have e1 : ∑ i : Fin (4*k+2), g i =
      ∑ w : Fin (Fintype.card (Fin (4*k+2))), (if Even w.val then (1:ℕ) else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    exact Equiv.sum_comp f (fun w => if Even w.val then (1:ℕ) else 0)
  have e2 : ∑ w : Fin (Fintype.card (Fin (4*k+2))), (if Even w.val then (1:ℕ) else 0)
      = ∑ x ∈ Finset.range (Fintype.card (Fin (4*k+2))), (if Even x then (1:ℕ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun x => if Even x then (1:ℕ) else 0) _
  rw [e1, e2]
  simp only [Fintype.card_fin]
  rw [show 4*k+2 = 2*(2*k+1) by ring]
  exact Gk_not_neighborhoodPrime_evens _
end

section
theorem Gk_not_neighborhoodPrime_coverPQ (k : ℕ) (g : ℕ → ℕ) (hH : ∀ v : Fin (4 * k + 2), ∃ u : Fin (4 * k + 2), (Gk k).Adj v u ∧ g u.val = 1) : (∀ i, i < k → (g (4 * i + 2) = 1 ∨ g (4 * i + 4) = 1)) ∧ (∀ i, i < k → (g (4 * i + 3) = 1 ∨ g (4 * i + 5) = 1)) := by
  constructor
  · intro i hi
    obtain ⟨u, hu, hgu⟩ := hH ⟨4*i+3, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 4*i+2 ∨ u.val = 4*i+4 := by omega
    rcases h with h | h
    · left; rw [← h]; exact hgu
    · right; rw [← h]; exact hgu
  · intro i hi
    obtain ⟨u, hu, hgu⟩ := hH ⟨4*i+4, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 4*i+3 ∨ u.val = 4*i+5 := by omega
    rcases h with h | h
    · left; rw [← h]; exact hgu
    · right; rw [← h]; exact hgu
end

section
theorem Gk_not_neighborhoodPrime_cover123 (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℕ) (hH : ∀ v : Fin (4 * k + 2), ∃ u : Fin (4 * k + 2), (Gk k).Adj v u ∧ g u.val = 1) : (g 0 = 1 ∨ g (4 * k) = 1) ∧ (∃ i, i ≤ k ∧ g (4 * i + 1) = 1) ∧ (g 0 = 1 ∨ ∃ j, j < k ∧ g (4 * j + 2) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, hu, hgu⟩ := hH ⟨4*k+1, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 0 ∨ u.val = 4*k := by omega
    rcases h with h | h
    · left; rw [← h]; exact hgu
    · right; rw [← h]; exact hgu
  · obtain ⟨u, hu, hgu⟩ := hH ⟨0, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val % 4 = 1 := by omega
    refine ⟨u.val / 4, by omega, ?_⟩
    rw [show 4 * (u.val / 4) + 1 = u.val by omega]
    exact hgu
  · obtain ⟨u, hu, hgu⟩ := hH ⟨1, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 0 ∨ u.val % 4 = 2 := by omega
    rcases h with h | h
    · left; rw [← h]; exact hgu
    · right
      refine ⟨u.val / 4, by omega, ?_⟩
      rw [show 4 * (u.val / 4) + 2 = u.val by omega]
      exact hgu
end

section
theorem Gk_not_neighborhoodPrime_cover45 (k : ℕ) (g : ℕ → ℕ) (hH : ∀ v : Fin (4 * k + 2), ∃ u : Fin (4 * k + 2), (Gk k).Adj v u ∧ g u.val = 1) : (∀ j, j < k → (g (4 * j + 3) = 1 ∨ ∃ i, i ≤ j ∧ g (4 * i + 1) = 1)) ∧ (∀ i, 1 ≤ i → i < k → (g 0 = 1 ∨ g (4 * i) = 1 ∨ ∃ j, i ≤ j ∧ j < k ∧ g (4 * j + 2) = 1)) := by
  constructor
  · intro j hj
    obtain ⟨u, hu, hgu⟩ := hH ⟨4*j+2, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 4*j+3 ∨ (u.val % 4 = 1 ∧ u.val < 4*j+2) := by omega
    rcases h with h | h
    · left; rw [← h]; exact hgu
    · right
      refine ⟨u.val / 4, by omega, ?_⟩
      rw [show 4 * (u.val / 4) + 1 = u.val by omega]
      exact hgu
  · intro i h1 h2
    obtain ⟨u, hu, hgu⟩ := hH ⟨4*i+1, by omega⟩
    rw [Gk_not_neighborhoodPrime_adj] at hu
    try simp only [Fin.val_mk] at hu
    have := u.isLt
    have h : u.val = 0 ∨ u.val = 4*i ∨ (u.val % 4 = 2 ∧ 4*i+1 < u.val) := by omega
    rcases h with h | h | h
    · left; rw [← h]; exact hgu
    · right; left; rw [← h]; exact hgu
    · right; right
      refine ⟨u.val / 4, by omega, by omega, ?_⟩
      rw [show 4 * (u.val / 4) + 2 = u.val by omega]
      exact hgu
end

section
theorem Gk_not_neighborhoodPrime_U (k : ℕ) (g : ℕ → ℕ) (hF2 : ∃ i, i ≤ k ∧ g (4 * i + 1) = 1) (hF4 : ∀ j, j < k → (g (4 * j + 3) = 1 ∨ ∃ i, i ≤ j ∧ g (4 * i + 1) = 1)) : ∃ m, g 1 = 0 → m < k ∧ g (4 * m + 3) = 1 ∧ g (4 * m + 5) = 1 := by
  classical
  have hs := Nat.find_spec hF2
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨Nat.find hF2 - 1, fun h1 => ?_⟩
  have hn0 : Nat.find hF2 ≠ 0 := by
    intro h0
    have := hs2
    rw [h0] at this
    simp at this
    omega
  rcases hF4 (Nat.find hF2 - 1) (by omega) with h | ⟨i, hi, hgi⟩
  · refine ⟨by omega, h, ?_⟩
    rw [show 4 * (Nat.find hF2 - 1) + 5 = 4 * Nat.find hF2 + 1 by omega]
    exact hs2
  · have := Nat.find_min' hF2 ⟨by omega, hgi⟩
    omega
end

section
theorem Gk_not_neighborhoodPrime_W (k : ℕ) (g : ℕ → ℕ) (hF1 : g 0 = 1 ∨ g (4 * k) = 1) (hF3 : g 0 = 1 ∨ ∃ j, j < k ∧ g (4 * j + 2) = 1) (hF5 : ∀ i, 1 ≤ i → i < k → (g 0 = 1 ∨ g (4 * i) = 1 ∨ ∃ j, i ≤ j ∧ j < k ∧ g (4 * j + 2) = 1)) : ∃ M, g 0 = 0 → M < k ∧ g (4 * M + 2) = 1 ∧ g (4 * M + 4) = 1 := by
  classical
  by_cases h0 : g 0 = 0
  · have hF1' : g (4*k) = 1 := by
      rcases hF1 with h | h
      · omega
      · exact h
    obtain ⟨j0, hj0, hgj0⟩ : ∃ j, j < k ∧ g (4*j+2) = 1 := by
      rcases hF3 with h | h
      · omega
      · exact h
    have hle : Nat.findGreatest (fun j => g (4*j+2) = 1) (k-1) ≤ k-1 := Nat.findGreatest_le _
    have hspec : g (4 * Nat.findGreatest (fun j => g (4*j+2) = 1) (k-1) + 2) = 1 :=
      Nat.findGreatest_spec (P := fun j => g (4*j+2) = 1) (show j0 ≤ k-1 by omega) hgj0
    have hgr : ∀ j, Nat.findGreatest (fun j => g (4*j+2) = 1) (k-1) < j → j ≤ k - 1 →
        ¬ g (4*j+2) = 1 := fun j h1 h2 =>
      Nat.findGreatest_is_greatest (P := fun j => g (4*j+2) = 1) h1 h2
    generalize Nat.findGreatest (fun j => g (4*j+2) = 1) (k-1) = M at hle hspec hgr
    refine ⟨M, fun _ => ⟨by omega, hspec, ?_⟩⟩
    by_cases hk : M + 1 = k
    · rw [show 4*M+4 = 4*k by omega]; exact hF1'
    · rcases hF5 (M+1) (by omega) (by omega) with h | h | ⟨j, hj1, hj2, hj⟩
      · omega
      · rw [show 4*M+4 = 4*(M+1) by ring]; exact h
      · exact absurd hj (hgr j (by omega) (by omega))
  · exact ⟨0, fun h => absurd h h0⟩
end

section
theorem Gk_not_neighborhoodPrime_decomp (g : ℕ → ℕ) (t : ℕ) : ∑ x ∈ Finset.range (4 * t + 2), g x = g 0 + g 1 + ∑ i ∈ Finset.range t, (g (4 * i + 2) + g (4 * i + 3) + g (4 * i + 4) + g (4 * i + 5)) := by
  induction t with
  | zero => simp [Finset.sum_range_succ]
  | succ t ih =>
    rw [show 4 * (t + 1) + 2 = 4 * t + 2 + 1 + 1 + 1 + 1 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show 4 * t + 2 + 1 = 4 * t + 3 by ring, show 4 * t + 3 + 1 = 4 * t + 4 by ring,
      show 4 * t + 4 + 1 = 4 * t + 5 by ring]
    ring
end

section
theorem Gk_not_neighborhoodPrime_blocksum (k m M : ℕ) (g : ℕ → ℕ) (hg1 : ∀ x, g x ≤ 1) (hP : ∀ i, i < k → (g (4 * i + 2) = 1 ∨ g (4 * i + 4) = 1)) (hQ : ∀ i, i < k → (g (4 * i + 3) = 1 ∨ g (4 * i + 5) = 1)) (hm : g 1 = 0 → m < k ∧ g (4 * m + 3) = 1 ∧ g (4 * m + 5) = 1) (hM : g 0 = 0 → M < k ∧ g (4 * M + 2) = 1 ∧ g (4 * M + 4) = 1) : 2 * k + 2 ≤ g 0 + g 1 + ∑ i ∈ Finset.range k, (g (4 * i + 2) + g (4 * i + 3) + g (4 * i + 4) + g (4 * i + 5)) := by
  have g0s : g 0 = 0 ∨ g 0 = 1 := by have := hg1 0; omega
  have g1s : g 1 = 0 ∨ g 1 = 1 := by have := hg1 1; omega
  have key : ∀ i ∈ Finset.range k,
      2 + (if i = m then 1 - g 1 else 0) + (if i = M then 1 - g 0 else 0) ≤
        (g (4 * i + 2) + g (4 * i + 3) + g (4 * i + 4) + g (4 * i + 5)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have p1 := hP i hi
    have q1 := hQ i hi
    have c2 := hg1 (4 * i + 2)
    have c3 := hg1 (4 * i + 3)
    have c4 := hg1 (4 * i + 4)
    have c5 := hg1 (4 * i + 5)
    rcases g1s with h1 | h1
    · obtain ⟨-, a1, a2⟩ := hm h1
      rcases g0s with h0 | h0
      · obtain ⟨-, b1, b2⟩ := hM h0
        split_ifs <;> subst_vars <;> omega
      · split_ifs <;> subst_vars <;> omega
    · rcases g0s with h0 | h0
      · obtain ⟨-, b1, b2⟩ := hM h0
        split_ifs <;> subst_vars <;> omega
      · split_ifs <;> subst_vars <;> omega
  have hs := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_range] at hs ⊢
  rcases g1s with h1 | h1
  · have e1 := (hm h1).1
    rcases g0s with h0 | h0
    · have e2 := (hM h0).1
      split_ifs at hs <;> omega
    · split_ifs at hs <;> omega
  · rcases g0s with h0 | h0
    · have e2 := (hM h0).1
      split_ifs at hs <;> omega
    · split_ifs at hs <;> omega
end

section
theorem Gk_not_neighborhoodPrime (k : ℕ) (hk : 2 ≤ k) : ¬ IsNeighborhoodPrime (Gk k) := by
  unfold IsNeighborhoodPrime
  rintro ⟨f, hf⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨g, hg1, hg⟩ : ∃ g : ℕ → ℕ, (∀ x, g x ≤ 1) ∧ ∀ x (h : x < 4 * k + 2), g x = if Even (f ⟨x, h⟩).val then 1 else 0 := by
    refine ⟨fun x => if h : x < 4 * k + 2 then (if Even (f ⟨x, h⟩).val then 1 else 0) else 0, fun x => ?_, fun x h => ?_⟩
    · dsimp only
      split_ifs <;> omega
    · simp [h]
  have hE : ∀ u : Fin (4 * k + 2), Even (f u).val → g u.val = 1 := by
    intro u hu
    rw [hg u.val u.isLt]
    simp [hu]
  have hH : ∀ v : Fin (4 * k + 2), ∃ u : Fin (4 * k + 2), (Gk k).Adj v u ∧ g u.val = 1 := by
    intro v
    obtain ⟨u, hu, he⟩ := Gk_not_neighborhoodPrime_dom k hk1 f hf v
    exact ⟨u, hu, hE u he⟩
  have hcount : ∑ x ∈ Finset.range (4 * k + 2), g x = 2 * k + 1 := Gk_not_neighborhoodPrime_count k f g hg
  obtain ⟨hP, hQ⟩ := Gk_not_neighborhoodPrime_coverPQ k g hH
  obtain ⟨hF1, hF2, hF3⟩ := Gk_not_neighborhoodPrime_cover123 k hk1 g hH
  obtain ⟨hF4, hF5⟩ := Gk_not_neighborhoodPrime_cover45 k g hH
  obtain ⟨m, hm⟩ := Gk_not_neighborhoodPrime_U k g hF2 hF4
  obtain ⟨M, hM⟩ := Gk_not_neighborhoodPrime_W k g hF1 hF3 hF5
  have hb := Gk_not_neighborhoodPrime_blocksum k m M g hg1 hP hQ hm hM
  rw [← Gk_not_neighborhoodPrime_decomp g k, hcount] at hb
  omega
end

end NPL_Gk_not_np

/-! ## `Gk_hamiltonian_and_edge_count`: `G_k` is Hamiltonian, `2·|E| = 2n + (k-1)(k+2)` (`k ≥ 3`) -/
section NPL_Gk_ham_edges

section
theorem Gk_hamiltonian_and_edge_count_adj_succ (k : ℕ) (a b : Fin (4 * k + 2)) (h : b.val = (a.val + 1) % (4 * k + 2)) : (Gk k).Adj a b := by
  rw [Gk, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl h.symm)⟩
  intro hab
  have hv : a.val = b.val := by rw [hab]
  have ha := a.isLt
  rcases Nat.lt_or_ge (a.val + 1) (4 * k + 2) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · have h2 : a.val + 1 = 4 * k + 2 := by omega
    rw [h2, Nat.mod_self] at h
    omega
end

section
theorem Gk_hamiltonian_and_edge_count_ham (k : ℕ) : IsHamiltonianOrder (Gk k) := by
  unfold IsHamiltonianOrder
  refine ⟨finCongr (Fintype.card_fin _), fun i => ?_⟩
  apply Gk_hamiltonian_and_edge_count_adj_succ
  first
    | (simp only [finCongr_apply, Fin.coe_cast, Fin.val_mk, Fintype.card_fin]; done)
    | (simp [Fintype.card_fin, finCongr_apply]; done)
    | (show ((i.val + 1) % Fintype.card (Fin (4 * k + 2))) = (i.val + 1) % (4 * k + 2)
       rw [Fintype.card_fin])
end

section
theorem Gk_hamiltonian_and_edge_count_adj_lt_iff (k : ℕ) (a b : Fin (4 * k + 2)) (hab : a.val < b.val) : (Gk k).Adj a b ↔ (b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = 4 * k + 1) ∨ (a.val = 0 ∧ b.val % 4 = 1) ∨ (a.val % 4 = 1 ∧ b.val % 4 = 2)) := by
  have hb := b.isLt
  have ha1 : (a.val + 1) % (4 * k + 2) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hne : a ≠ b := fun e => by subst e; omega
  rw [Gk, SimpleGraph.fromRel_adj, ha1]
  simp only [ne_eq, hne, not_false_eq_true, true_and]
  rcases Nat.lt_or_ge (b.val + 1) (4 * k + 2) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    constructor <;> intro h <;> omega
  · have h2 : b.val + 1 = 4 * k + 2 := by omega
    rw [h2, Nat.mod_self]
    constructor <;> intro h <;> omega
end

section
theorem Gk_hamiltonian_and_edge_count_card_pairs {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] : G.edgeFinset.card = (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.Adj p.1 p.2) Finset.univ).card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp.1
      rw [h1, h2] at this
      exact absurd hq.1 (not_lt.mpr this.le)
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with hlt | hlt
      · exact ⟨(a, b), by simp [hlt, he], rfl⟩
      · exact ⟨(b, a), by simp [hlt, he.symm], Sym2.eq_swap⟩
end

section
theorem Gk_hamiltonian_and_edge_count_pairs_to_nat (k : ℕ) : (Finset.filter (fun p : Fin (4 * k + 2) × Fin (4 * k + 2) => p.1 < p.2 ∧ (Gk k).Adj p.1 p.2) Finset.univ).card = (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.2 = p.1 + 1 ∨ (p.1 = 0 ∧ p.2 = 4 * k + 1) ∨ (p.1 = 0 ∧ p.2 % 4 = 1) ∨ (p.1 % 4 = 1 ∧ p.2 % 4 = 2))) (Finset.range (4 * k + 2) ×ˢ Finset.range (4 * k + 2))).card := by
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : p.1.val < p.2.val := Fin.lt_def.mp hp.1
    have h2 := (Gk_hamiltonian_and_edge_count_adj_lt_iff k p.1 p.2 hlt).mp hp.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨p.1.isLt, p.2.isLt⟩, hlt, h2⟩
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨h1, h2⟩, hlt, hr⟩ := hq
    refine ⟨((⟨q.1, h1⟩ : Fin (4 * k + 2)), (⟨q.2, h2⟩ : Fin (4 * k + 2))), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.lt_def.mpr hlt, ?_⟩
    exact (Gk_hamiltonian_and_edge_count_adj_lt_iff k (⟨q.1, h1⟩ : Fin (4 * k + 2))
      (⟨q.2, h2⟩ : Fin (4 * k + 2)) hlt).mpr hr
end

section
theorem Gk_hamiltonian_and_edge_count_lt_pairs_succ (k : ℕ) : Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range (k + 1) ×ˢ Finset.range (k + 1)) = Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k) ∪ (Finset.range k).image (fun i : ℕ => (i, k)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hab⟩
    by_cases hbk : b = k
    · right
      exact ⟨a, by omega, rfl, hbk.symm⟩
    · left
      exact ⟨⟨by omega, by omega⟩, hab⟩
  · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, h1, h2⟩)
    · exact ⟨⟨by omega, by omega⟩, hab⟩
    · subst h1
      subst h2
      exact ⟨⟨by omega, by omega⟩, hi⟩
end

section
theorem Gk_hamiltonian_and_edge_count_card_lt_pairs (k : ℕ) : 2 * (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).card = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hd : Disjoint (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range n ×ˢ Finset.range n))
        ((Finset.range n).image (fun i : ℕ => (i, n))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hp hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq] at hp hq
      obtain ⟨i, hi, h1, h2⟩ := hq
      omega
    have hi : Function.Injective (fun i : ℕ => (i, n)) := fun x y h => by simpa using h
    rw [Gk_hamiltonian_and_edge_count_lt_pairs_succ, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ hi, Finset.card_range]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith [ih]
end

section
theorem Gk_hamiltonian_and_edge_count_T_subset (k : ℕ) : Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.2 = p.1 + 1 ∨ (p.1 = 0 ∧ p.2 = 4 * k + 1) ∨ (p.1 = 0 ∧ p.2 % 4 = 1) ∨ (p.1 % 4 = 1 ∧ p.2 % 4 = 2))) (Finset.range (4 * k + 2) ×ˢ Finset.range (4 * k + 2)) ⊆ (Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) ∪ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) ∪ (Finset.Ico 1 k).image (fun i : ℕ => ((0 : ℕ), 4 * i + 1)) ∪ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).image (fun p : ℕ × ℕ => (4 * p.1 + 1, 4 * p.2 + 2)) := by
  intro ⟨a, b⟩ h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  obtain ⟨⟨ha, hb⟩, hab, hP⟩ := h
  simp only [Finset.mem_union]
  have hA1 : b = a + 1 → (a, b) ∈ (Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) := by
    intro e
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega),
      Prod.ext (by dsimp only <;> omega) (by dsimp only <;> omega)⟩
  have hA2 : a = 0 → b = 4 * k + 1 → (a, b) ∈ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) := by
    intro e1 e2
    exact Finset.mem_singleton.mpr (Prod.ext (by dsimp only <;> omega) (by dsimp only <;> omega))
  rcases hP with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl (Or.inl (Or.inl (hA1 e)))
  · exact Or.inl (Or.inl (Or.inr (hA2 e1 e2)))
  · by_cases h1 : b = 1
    · exact Or.inl (Or.inl (Or.inl (hA1 (by omega))))
    by_cases h2 : b = 4 * k + 1
    · exact Or.inl (Or.inl (Or.inr (hA2 e1 h2)))
    refine Or.inl (Or.inr ?_)
    exact Finset.mem_image.mpr ⟨b / 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Prod.ext (by dsimp only <;> omega) (by dsimp only <;> omega)⟩
  · by_cases h1 : b = a + 1
    · exact Or.inl (Or.inl (Or.inl (hA1 h1)))
    refine Or.inr ?_
    exact Finset.mem_image.mpr ⟨(a / 4, b / 4),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only <;> omega),
        Finset.mem_range.mpr (by dsimp only <;> omega)⟩, by dsimp only <;> omega⟩,
      Prod.ext (by dsimp only <;> omega) (by dsimp only <;> omega)⟩
end

section
theorem Gk_hamiltonian_and_edge_count_subset_T (k : ℕ) : (Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) ∪ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) ∪ (Finset.Ico 1 k).image (fun i : ℕ => ((0 : ℕ), 4 * i + 1)) ∪ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).image (fun p : ℕ × ℕ => (4 * p.1 + 1, 4 * p.2 + 2)) ⊆ Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.2 = p.1 + 1 ∨ (p.1 = 0 ∧ p.2 = 4 * k + 1) ∨ (p.1 = 0 ∧ p.2 % 4 = 1) ∨ (p.1 % 4 = 1 ∧ p.2 % 4 = 2))) (Finset.range (4 * k + 2) ×ˢ Finset.range (4 * k + 2)) := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_Ico,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
  rcases hx with ((⟨a, ha, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨⟨i, j⟩, hij, rfl⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩ <;> dsimp only <;> omega
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩ <;> dsimp only <;> omega
  · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩ <;> dsimp only <;> omega
  · obtain ⟨⟨hi, hj⟩, hlt⟩ := hij
    have hlt' : i < j := hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩ <;> dsimp only <;> omega
end

section
theorem Gk_hamiltonian_and_edge_count_disj (k : ℕ) (hk : 1 ≤ k) : Disjoint ((Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1))) ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) ∧ Disjoint ((Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) ∪ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ))) ((Finset.Ico 1 k).image (fun i : ℕ => ((0 : ℕ), 4 * i + 1))) ∧ Disjoint ((Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) ∪ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) ∪ (Finset.Ico 1 k).image (fun i : ℕ => ((0 : ℕ), 4 * i + 1))) ((Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).image (fun p : ℕ × ℕ => (4 * p.1 + 1, 4 * p.2 + 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    obtain ⟨a, h1⟩ := h1
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton,
      Finset.mem_Ico, Prod.mk.injEq] at h1 h2
    obtain ⟨i, h2⟩ := h2
    rcases h1 with ⟨a, h1⟩ | h1 <;> omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton,
      Finset.mem_Ico, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h1 h2
    obtain ⟨p, h2⟩ := h2
    rcases h1 with ((⟨a, h1⟩ | h1) | ⟨i, h1⟩) <;> omega
end

section
theorem Gk_hamiltonian_and_edge_count_card_ABC (k : ℕ) (hk : 1 ≤ k) : ((Finset.range (4 * k + 1)).image (fun a : ℕ => (a, a + 1)) ∪ ({(0, 4 * k + 1)} : Finset (ℕ × ℕ)) ∪ (Finset.Ico 1 k).image (fun i : ℕ => ((0 : ℕ), 4 * i + 1)) ∪ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).image (fun p : ℕ × ℕ => (4 * p.1 + 1, 4 * p.2 + 2))).card = 4 * k + 2 + (k - 1) + (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (Finset.range k ×ˢ Finset.range k)).card := by
  obtain ⟨h1, h2, h3⟩ := Gk_hamiltonian_and_edge_count_disj k hk
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1]
  have i1 : Function.Injective (fun a : ℕ => (a, a + 1)) := fun x y h => by
    simp only [Prod.mk.injEq] at h; exact h.1
  have i2 : Function.Injective (fun i : ℕ => ((0:ℕ), 4 * i + 1)) := fun x y h => by
    simp only [Prod.mk.injEq] at h; omega
  have i3 : Function.Injective (fun p : ℕ × ℕ => (4 * p.1 + 1, 4 * p.2 + 2)) := fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [Finset.card_image_of_injective _ i1, Finset.card_image_of_injective _ i2,
    Finset.card_image_of_injective _ i3, Finset.card_range, Finset.card_singleton,
    Nat.card_Ico]
  all_goals omega
end

section
theorem Gk_hamiltonian_and_edge_count_arith (k c : ℕ) (hk : 1 ≤ k) (hc : 2 * c = k * (k - 1)) : 2 * (4 * k + 2 + (k - 1) + c) = 2 * (4 * k + 2) + (k - 1) * (k + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  nlinarith [hc]
end

section
theorem Gk_hamiltonian_and_edge_count (k : ℕ) (hk : 3 ≤ k) :
    IsHamiltonianOrder (Gk k) ∧
      2 * (Gk k).edgeFinset.card = 2 * (4 * k + 2) + (k - 1) * (k + 2) := by
  refine ⟨Gk_hamiltonian_and_edge_count_ham k, ?_⟩
  rw [Gk_hamiltonian_and_edge_count_card_pairs (Gk k), Gk_hamiltonian_and_edge_count_pairs_to_nat k, Finset.Subset.antisymm (Gk_hamiltonian_and_edge_count_T_subset k) (Gk_hamiltonian_and_edge_count_subset_T k), Gk_hamiltonian_and_edge_count_card_ABC k (by omega)]
  exact Gk_hamiltonian_and_edge_count_arith k _ (by omega) (Gk_hamiltonian_and_edge_count_card_lt_pairs k)
end

end NPL_Gk_ham_edges

/-! ## The disproof of Conjecture 19, witness `Gk k` -/

/-- **Conjecture 19 of arXiv:1804.02473 is false**, for every `n = 4k+2 ≥ 14`: there is a
Hamiltonian graph on `n` vertices with `3·|E| > 4·n` (i.e. more than `n + n/3` edges) that is not
neighbourhood-prime. (Intended witness: `Gk k` with its `DecidableRel` instance.) -/
theorem npl_conj19_false (k : ℕ) (hk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (4 * k + 2))) (_ : DecidableRel G.Adj),
      IsHamiltonianOrder G ∧ 4 * (4 * k + 2) < 3 * G.edgeFinset.card ∧
        ¬ IsNeighborhoodPrime G := by
  obtain ⟨hHam, hE⟩ := Gk_hamiltonian_and_edge_count k hk
  have hlt : 4 * (4 * k + 2) < 3 * (Gk k).edgeFinset.card := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hsub : m + 3 - 1 = m + 2 := by omega
    rw [hsub] at hE
    nlinarith [hE, Nat.zero_le (m * m)]
  exact ⟨Gk k, inferInstance, hHam, hlt, Gk_not_neighborhoodPrime k (by omega)⟩
