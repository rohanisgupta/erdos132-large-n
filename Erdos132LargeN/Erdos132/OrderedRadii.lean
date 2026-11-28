import Erdos132.Foundation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Polar coordinates on the selected subsequence. The index into the original
chain is also retained, so its §3 row estimates can be applied to this very sequence. -/
structure OrderedRadii (P : ℕ → ℂ) (ell n s density : ℕ) where
  (L : ℕ) (o : ℂ) (idx : ℕ → ℕ) (R : ℕ → ℝ) (z : ℕ → Circle)
  ordered : StrictMonoOn idx (range L : Finset ℕ)
  inside : ∀ i < L, idx i < ell
  polar : ∀ i < L, P (idx i) = o+(R i:ℂ)*(z i:ℂ)
  chain : n ≤ density*L ∧ (changes R L).card*(2*s) ≤ n
  points : (∀ i < L, 0<R i) ∧ Set.InjOn (fun i => (R i,z i)) (range L : Finset ℕ)

private theorem bound_changes (R : ℕ → ℝ) (group : ℕ → ℕ) (L b : ℕ)
    (mono : MonotoneOn group (range L : Finset ℕ))
    (room : ∀ i<L, group i < b)
    (same : ∀ i<L, ∀ j<L, group i=group j → R i=R j) : (changes R L).card ≤ b := by
  have sub (i) (hi : i ∈ changes R L) := mem_filter.mp hi
  have sep (i j) (hi : i ∈ changes R L) (hj : j ∈ changes R L) (lt : i<j) : group i≠group j := by
    intro he
    obtain ⟨hi₀,hs,hn⟩ := sub i hi
    have hnext := mem_range.mpr hs
    have lo := mono hi₀ hnext (Nat.le_succ i)
    have up := mono hnext (sub j hj).1 lt
    exact hn (same i (mem_range.mp hi₀) _ hs (by omega))
  rw [←card_range b]
  apply card_le_card_of_injOn group
  · intro i hi
    exact mem_range.mpr (room i (mem_range.mp (sub i hi).1))
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep _ _ hi hj h he).elim
    · exact h
    · exact (sep _ _ hj hi h he.symm).elim

/-- §7, pass from disjoint ordered blocks at one centre to the two fields
`chain` and `points` in `EarlierSections`. Each change is charged to the
last selected index in its original block. -/
theorem ordered_radii (P : ℕ → ℂ) (ell n s b G C : ℕ) (hs : 0<s)
    (full : b*(2*s) ≤ ell) (ambient : ell ≤ n) (density : n ≤ C*(b*s))
    (hinj : Set.InjOn P (range ell : Finset ℕ))
    (V : ℕ → Finset ℂ) (within : ∀ i < b, V i ⊆ (block (2*s) i).image P)
    (o : ℂ) (U : Finset ℕ) (sU : U ⊆ range b) (cU : b ≤ 8*U.card)
    (assigned : ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ G*A.card ∧ ∃ r : ℝ,
      0<r ∧ ∀ x ∈ A, dist x o=r) : Nonempty (OrderedRadii P ell n s (8*C*G)) := by
  choose! A sub size r pos onC using assigned
  let w := 2*s
  have hw : 0<w := by dsimp [w]; omega
  let K := fun i => (block w i).filter fun j => P j ∈ A i
  let D := U.biUnion K
  have ksub (i) : K i ⊆ block w i := filter_subset .. 
  have blockID {i j} (hj : j ∈ K i) : j/w=i := (member_block hw).mp (ksub i hj)
  have kd (i) (hi : i ∈ U) : (A i).card ≤ (K i).card := by
    have sur : A i ⊆ (K i).image P := by
      intro x hx
      obtain ⟨j,hj,he⟩ := mem_image.mp (within i (mem_range.mp (sU hi)) (sub i hi hx))
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,he ▸ hx⟩,he⟩
    exact (card_le_card sur).trans card_image_le
  have count : D.card=∑ i ∈ U, (K i).card := card_biUnion (by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun x hx hy => hne ((blockID hx).symm.trans (blockID hy))))
  have big : n ≤ (8*C*G)*D.card := by
    have floor := sum_floor U (fun i => G*(K i).card) s (fun i hi =>
      (size i hi).trans (Nat.mul_le_mul_left G (kd i hi)))
    rw [←mul_sum,←count] at floor
    nlinarith only [density,Nat.mul_le_mul_left C (Nat.mul_le_mul_right s cU),
      Nat.mul_le_mul_left (8*C) floor]
  let idx := fun i : ℕ => if h : i<D.card then D.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have memI (i) (hi : i<D.card) : idx i ∈ D := by
    simp [idx,hi]
  have mono : StrictMonoOn idx (range D.card : Finset ℕ) := by
    intro i hi j hj h
    have h' : (⟨i,mem_range.mp hi⟩ : Fin D.card)<⟨j,mem_range.mp hj⟩ := h
    simpa [idx,mem_range.mp hi,mem_range.mp hj] using (D.orderEmbOfFin rfl).strictMono h'
  let g := fun i => idx i/w
  have row (i) (hi : i<D.card) : g i ∈ U ∧ idx i ∈ K (g i) := by
    obtain ⟨j,hj,hk⟩ := mem_biUnion.mp (memI i hi)
    have eq : g i=j := blockID hk
    exact eq.symm ▸ ⟨hj,hk⟩
  have inside (i) (hi : i<D.card) : idx i<ell := by
    obtain ⟨hg,hk⟩ := row i hi
    have hb := mem_range.mp (sU hg)
    exact lt_of_lt_of_le (mem_Ico.mp (ksub _ hk)).2 ((Nat.mul_le_mul_right w hb).trans full)
  let R := fun i => dist (P (idx i)) o
  let z := fun i => Circle.exp ((P (idx i)-o).arg)
  have polar (i) : P (idx i) = o+(R i:ℂ)*(z i:ℂ) := by
    simp [R,z,dist_eq_norm,Complex.norm_mul_exp_arg_mul_I]
  have rad (i) (hi : i<D.card) : R i=r (g i) :=
    onC _ (row i hi).1 _ (mem_filter.mp (row i hi).2).2
  have cc := bound_changes R g D.card b
    (fun x hx y hy h => Nat.div_le_div_right (mono.monotoneOn hx hy h))
    (fun i hi => mem_range.mp (sU (row i hi).1))
    (fun i hi j hj h => by rw [rad i hi,rad j hj,h])
  refine ⟨⟨D.card,o,idx,R,z,mono,inside,fun i _ => polar i,
    ⟨big,(Nat.mul_le_mul_right (2*s) cc).trans (full.trans ambient)⟩,?_,?_⟩⟩
  · intro i hi
    rw [rad i hi]
    exact pos _ (row i hi).1
  · intro i hi j hj h
    have hr := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    change R i=R j at hr
    change z i=z j at hz
    apply mono.injOn hi hj
    apply hinj (mem_range.mpr (inside i (mem_range.mp hi))) (mem_range.mpr (inside j (mem_range.mp hj)))
    rw [polar i,polar j,hr,hz]

end
end Erdos132
