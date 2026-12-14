import Mathlib.Combinatorics.SimpleGraph.Metric
import Lean

/-!
# An infinite family of counterexamples to Liu et al., Theorem 9

J.-B. Liu, M. F. Nadeem, H. M. A. Siddiqui and W. Nazir,
"Computing Metric Dimension of Certain Families of Toeplitz Graphs",
IEEE Access 7 (2019), 126734–126741, DOI 10.1109/ACCESS.2019.2938579.

Vertex x : Fin n stands for the paper's v_(x+1). All distances are Mathlib
shortest-walk distances. Two explicit distance functions are certified by
an edge inequality and paths decreasing their values by one at each step.
The final declaration negates the universal statement of Theorem 9.
-/

namespace Toeplitz
open SimpleGraph Finset

/-- Edges have absolute label difference 1 or t. -/
def graph (n t : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
                        x.val + t = y.val ∨ y.val + t = x.val)
  symm := ⟨by intro x y h; omega⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

section General
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Distinct vertices have distinct vectors of distances to the landmarks. -/
def Resolves (S : Finset V) : Prop :=
  ∀ x y : V, (∀ z ∈ S, G.dist x z = G.dist y z) → x = y

noncomputable def metricDimension : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, Resolves G S ∧ S.card = k}

omit [Fintype V] in
lemma potential_bound (f : V → ℕ) (h : ∀ x y, G.Adj x y → f x ≤ f y + 1)
    {x y : V} (p : G.Walk x y) : f x ≤ f y + p.length := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    rw [Walk.length_cons]
    have := h _ _ e
    omega

omit [Fintype V] in
lemma exact_distance (r : V) (f : V → ℕ) (hz : f r = 0)
    (step : ∀ x y, G.Adj x y → f x ≤ f y + 1)
    (down : ∀ x, x ≠ r → ∃ y, G.Adj x y ∧ f x = f y + 1) (x : V) :
    G.Reachable x r ∧ G.dist x r = f x := by
  have path (v : V) : ∃ p : G.Walk v r, p.length = f v := by
    induction v using (measure f).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v; exact ⟨.nil, by simp [hz]⟩
      obtain ⟨w,e,he⟩ := down v hv
      obtain ⟨p,hp⟩ := ih w (show f w < f v by omega)
      exact ⟨.cons e p, by rw [Walk.length_cons,hp,he]⟩
  obtain ⟨p,hp⟩ := path x
  have hr : G.Reachable x r := ⟨p⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have := potential_bound G f step q
  have := G.dist_le p
  exact ⟨hr,by omega⟩

omit [Fintype V] in
lemma dimension_two [DecidableEq V] (a b : V) (ne : a ≠ b) (res : Resolves G {a,b})
    (two : ∀ z, ∃ x y, x ≠ y ∧ G.Adj x z ∧ G.Adj y z) : metricDimension G = 2 := by
  let opts := {k : ℕ | ∃ S : Finset V, Resolves G S ∧ S.card = k}
  have h : 2 ∈ opts := ⟨{a,b},res,card_pair ne⟩
  refine Nat.le_antisymm (Nat.sInf_le h) ?_
  obtain ⟨S,hs,he⟩ := Nat.sInf_mem (show opts.Nonempty from ⟨2,h⟩)
  change 2 ≤ sInf opts
  by_contra! small
  have le : S.card ≤ 1 := by omega
  by_cases hS : S.Nonempty
  · obtain ⟨z,hz⟩ := hS
    obtain ⟨x,y,hxy,hx,hy⟩ := two z
    apply hxy
    apply hs
    intro w hw
    rw [card_le_one.mp le w hw z hz,dist_eq_one_iff_adj.mpr hx,dist_eq_one_iff_adj.mpr hy]
  · exact ne (hs a b (fun z hz => (hS ⟨z,hz⟩).elim))
end General

/-- The 2019 claim with all its parameter restrictions. Step 1 always connects
the graph. We also prove connectivity explicitly for the counterexamples. -/
def Theorem9 : Prop := ∀ n t : ℕ, Odd t → 5 ≤ t → t + 2 ≤ n →
  metricDimension (graph n t) = 3

def leftDist (t x : ℕ) : ℕ :=
  if x < t then min x (t+1-x) else x-t+1

def innerDist (t s x : ℕ) : ℕ :=
  if x < s then s-x
  else if x < t then min (x-s) (s+t+1-x)
  else s+t+1-x

section Family
variable {s t : ℕ} (hs : 2 ≤ s) (ht : 2*s+3 ≤ t)
include hs ht
local notation "G" => graph (t+s) t
local notation "Z" => (Fin.mk 0 (by omega) : Fin (t+s))
local notation "B" => (Fin.mk s (by omega) : Fin (t+s))

lemma left_dist (x : Fin (t+s)) :
    (G).Reachable x Z ∧ (G).dist x Z = leftDist t x.val := by
  apply exact_distance G Z (fun v => leftDist t v.val)
  · simp [leftDist]; omega
  · intro v w e
    change _ ∧ (_ ∨ _ ∨ _ ∨ _) at e
    unfold leftDist
    split_ifs <;> omega
  · intro v h
    simp only [ne_eq, Fin.ext_iff] at h
    by_cases hi : t ≤ v.val
    · refine ⟨⟨v.val-t, by omega⟩,?_,?_⟩
      · change _ ∧ (_ ∨ _ ∨ _ ∨ _); simp only [ne_eq, Fin.ext_iff]; omega
      · simp only [leftDist]; split_ifs <;> omega
    by_cases hh : v.val ≤ t+1-v.val
    · refine ⟨⟨v.val-1, by omega⟩,?_,?_⟩
      · change _ ∧ (_ ∨ _ ∨ _ ∨ _); simp only [ne_eq, Fin.ext_iff]; omega
      · simp only [leftDist]; split_ifs <;> omega
    · refine ⟨⟨v.val+1, by omega⟩,?_,?_⟩
      · exact ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
      · simp only [leftDist]; split_ifs <;> omega

lemma inner_dist (x : Fin (t+s)) :
    (G).dist x B = innerDist t s x.val := by
  refine (exact_distance G B (fun v => innerDist t s v.val) ?_ ?_ ?_ x).2
  · simp [innerDist]; omega
  · intro v w e
    change _ ∧ (_ ∨ _ ∨ _ ∨ _) at e
    unfold innerDist
    split_ifs <;> omega
  · intro v h
    simp only [ne_eq, Fin.ext_iff] at h
    by_cases hi : t ≤ v.val
    · refine ⟨⟨v.val-t, by omega⟩,?_,?_⟩
      · change _ ∧ (_ ∨ _ ∨ _ ∨ _); simp only [ne_eq, Fin.ext_iff]; omega
      · simp only [innerDist]; split_ifs <;> omega
    by_cases hh : s < v.val ∧ v.val-s ≤ s+t+1-v.val
    · refine ⟨⟨v.val-1, by omega⟩,?_,?_⟩
      · change _ ∧ (_ ∨ _ ∨ _ ∨ _); simp only [ne_eq, Fin.ext_iff]; omega
      · simp only [innerDist]; split_ifs <;> omega
    · refine ⟨⟨v.val+1, by omega⟩,?_,?_⟩
      · exact ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
      · simp only [innerDist]; split_ifs <;> omega

theorem connected : (G).Connected := by
  have : Nonempty (Fin (t+s)) := ⟨Z⟩
  exact ⟨fun x y => (left_dist hs ht x).1.trans (left_dist hs ht y).1.symm⟩

theorem landmarks : Resolves G {Z,B} := by
  intro x y h
  have h₀ := h Z (by simp)
  have h₁ := h B (by simp)
  rw [(left_dist hs ht x).2,(left_dist hs ht y).2] at h₀
  rw [inner_dist hs ht x,inner_dist hs ht y] at h₁
  apply Fin.ext
  unfold leftDist at h₀
  unfold innerDist at h₁
  split_ifs at * <;> omega

lemma two_neighbors (z : Fin (t+s)) : ∃ x y, x ≠ y ∧ (G).Adj x z ∧ (G).Adj y z := by
  by_cases lo : z.val = 0
  · refine ⟨⟨1,by omega⟩,⟨t,by omega⟩,?_⟩
    simp only [graph,ne_eq,Fin.ext_iff]
    omega
  by_cases hi : z.val + 1 = t+s
  · refine ⟨⟨z.val-1,by omega⟩,⟨z.val-t,by omega⟩,?_⟩
    simp only [graph,ne_eq,Fin.ext_iff]
    omega
  · refine ⟨⟨z.val-1,by omega⟩,⟨z.val+1,by omega⟩,?_⟩
    refine ⟨?_,⟨?_,Or.inl ?_⟩,⟨?_,Or.inr (Or.inl rfl)⟩⟩ <;> simp [Fin.ext_iff] <;> omega

/-- No parity assumption is needed for this exact value. -/
theorem family : metricDimension (graph (t+s) t) = 2 :=
  dimension_two G Z B (by simp only [ne_eq, Fin.ext_iff]; omega)
    (landmarks hs ht) (two_neighbors hs ht)

end Family

theorem nine : (graph 9 7).Connected ∧ metricDimension (graph 9 7) = 2 :=
  ⟨connected (s := 2) (t := 7) (by decide) (by decide),
   family (s := 2) (t := 7) (by decide) (by decide)⟩

/-- Every odd t ≥ 7 gives a counterexample at n = t+2. -/
theorem infinite_family (t : ℕ) (ht : 7 ≤ t) (ho : Odd t) :
    Odd t ∧ 5 ≤ t ∧ t+2 ≤ t+2 ∧ (graph (t+2) t).Connected ∧
      metricDimension (graph (t+2) t) ≠ 3 := by
  refine ⟨ho,by omega,le_rfl,connected (by decide) ht,?_⟩
  rw [family (by decide) ht]
  decide

/-- A twelve-vertex witness outside the class of theta graphs. -/
theorem twelve : (graph 12 9).Connected ∧ metricDimension (graph 12 9) = 2 :=
  ⟨connected (s := 3) (t := 9) (by decide) (by decide),
   family (s := 3) (t := 9) (by decide) (by decide)⟩

/-- Every s ≥ 3 supplies a different counterexample with t = 2s+3 and n = 3s+3. -/
theorem growing_family (s : ℕ) (hs : 3 ≤ s) :
    let t := 2*s+3
    let n := t+s
    Odd t ∧ 5 ≤ t ∧ t+2 ≤ n ∧ (graph n t).Connected ∧ metricDimension (graph n t) ≠ 3 := by
  dsimp only
  have h : 2 ≤ s := by omega
  refine ⟨⟨s+1,by omega⟩,by omega,by omega,connected h le_rfl,?_⟩
  rw [family h le_rfl]
  decide

theorem theorem9_false : ¬ Theorem9 := by
  intro claim
  have h := claim 12 9 ⟨4,rfl⟩ (by decide) (by decide)
  exact (by decide : (2 : ℕ) ≠ 3) (twelve.2.symm.trans h)

end Toeplitz
