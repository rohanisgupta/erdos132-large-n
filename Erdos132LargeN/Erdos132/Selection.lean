import Erdos132.Blocks

namespace Erdos132
open Finset Motion
open scoped Pointwise
noncomputable section
open Classical

def admissible (V : ℕ → Finset ℂ) (k s i j : ℕ) : Prop :=
  i ≠ j ∧ (lengths (V i) (V j)).card ≤ k*s

/-- The §6 anchor lemma, including the common lists for all partners of one anchor. -/
def Anchors (V : ℕ → Finset ℂ) (b k s J F : ℕ) : Prop :=
  ∀ a < b, ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ F ∧ Z.card ≤ F ∧
    (∀ f ∈ Z, ∃ z, f.atPoint z ≠ 0) ∧ ∀ i < b, admissible V k s a i →
    (∀ f ∈ Z, ∀ x ∈ V i, f.atPoint x ≠ 0) →
    ∃ p ∈ V i, ∃ S : Finset Motion, S ⊆ M ∧ s ≤ J*S.card ∧
      Set.InjOn (fun u : Motion => u.act p) S ∧ ∀ u ∈ S, u.act p ∈ V i

private theorem repeated_rotations (V : ℕ → Finset ℂ) (b : ℕ)
    (once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (I : Finset ℕ) (subI : I ⊆ range b) (M : Finset Motion) (S : ℕ → Finset Motion)
    (p : ℕ → ℂ) (sub : ∀ i ∈ I, S i ⊆ M) (actmem : ∀ i ∈ I, ∀ g ∈ S i, g.act (p i) ∈ V i) :
    (I.filter (fun i => ¬Set.InjOn Motion.rot (S i))).card ≤ M.card^2 := by
  let bad := fun (e : Motion × Motion) => if e.1=e.2 ∨ e.1.rot≠e.2.rot then ∅ else
    (range b).filter fun i => ∃ x ∈ V i, ∃ y ∈ V i, x-y=e.1.shift-e.2.shift
  have cap (e : Motion × Motion) : (bad e).card ≤ 1 := by
    dsimp only [bad]
    split_ifs with he
    · simp
    · apply once
      intro hz
      exact he (Or.inl (Motion.ext' (by tauto) (sub_eq_zero.mp hz)))
  have cover : I.filter (fun i => ¬Set.InjOn Motion.rot (S i)) ⊆ (M ×ˢ M).biUnion bad := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    simp only [Set.InjOn,not_forall] at hn
    push_neg at hn
    obtain ⟨u,hu,v,hv,hr,hne⟩ := hn
    refine mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨sub i hi hu, sub i hi hv⟩,?_⟩
    dsimp only [bad]
    rw [if_neg (by simp [hne,hr])]
    apply mem_filter.mpr
    refine ⟨subI hi,u.act (p i),actmem i hi u hu,v.act (p i),actmem i hi v hv,?_⟩
    simp [act,hr]
  exact (card_le_card cover).trans (card_biUnion_le.trans ((sum_cap _ _ 1 (fun e _ => cap e)).trans_eq
    (by simp [pow_two])))

/-- Discard the bad partners of one anchor, exceptional loci, and blocks containing
repeated linear parts. All cardinality estimates count blocks of the original chain. -/
theorem select_motions (V : ℕ → Finset ℂ) (b k s J F : ℕ) (hb : 0<b)
    (hF : 200*F^2 ≤ b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ I : Finset ℕ, I ⊆ range b ∧ b ≤ 2*I.card ∧ ∃ M : Finset Motion, M.card ≤ F ∧
      ∃ p : ℕ → ℂ, ∃ S : ℕ → Finset Motion, ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧
        s ≤ J*(S i).card ∧ Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
        (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i) := by
  obtain ⟨a,ha,small⟩ := thin_row (nonempty_range_iff.mpr (by omega : b≠0))
    (fun i j => ¬admissible V k s i j)
  rw [card_range] at small
  obtain ⟨M,Z,hM,hZ,nz,find⟩ := anchor a (mem_range.mp ha)
  let B := (range b).filter (fun i => ¬admissible V k s a i)
  have cB : 100*B.card ≤ b := by
    apply Nat.le_of_mul_le_mul_right (c:=b) _ hb
    have sm : b*B.card ≤ (blockPairs (range b) (fun i j => ¬admissible V k s i j)).card := by
      convert small using 1
      congr 2
      ext i
      simp [B]
    
    nlinarith only [few,Nat.mul_le_mul_left 10000 sm,
      Nat.zero_le (b*B.card)]
  let hit := fun f : Quad => (range b).filter fun i => ∃ x ∈ V i, f.atPoint x=0
  let ZB := Z.biUnion hit
  have cZ : 200*ZB.card ≤ b := by
    by_cases h : 0<F
    · apply Nat.le_of_mul_le_mul_right (c:=F) _ h
      have hc := Nat.mul_le_mul_left (200*F) (card_biUnion_le (s:=Z) (t:=hit))
      rw [mul_sum] at hc
      have hsum := sum_cap Z (fun f => 200*F*(hit f).card) b (fun f hf => locus f (nz f hf))
      nlinarith only [hc,hsum,Nat.mul_le_mul_right b hZ]
    · have : Z=∅ := card_eq_zero.mp (by omega)
      simp [ZB,this]
  let I := range b \ (B ∪ ZB)
  have sI : I ⊆ range b := sdiff_subset
  have cI := card_le_card_sdiff_add_card (s:=range b) (t:=B ∪ ZB)
  rw [card_range] at cI
  change b ≤ I.card + _ at cI
  have cU := card_union_le B ZB
  have loc (i) (hi : i ∈ I) := (mem_sdiff.mp hi).2
  have ex (i) (hi : i ∈ I) := find i (mem_range.mp (sI hi))
    (by apply Classical.byContradiction; intro hn; exact loc i hi (mem_union_left _ (mem_filter.mpr ⟨sI hi,hn⟩)))
    (by intro f hf x hx hn; exact loc i hi (mem_union_right _ (mem_biUnion.mpr
      ⟨f,hf,mem_filter.mpr ⟨sI hi,x,hx,hn⟩⟩)))
  choose! p hp S sub size inj im using ex
  let D := I.filter fun i => ¬Set.InjOn Motion.rot (S i)
  have hD := repeated_rotations V b once I sI M S p sub im
  change D.card ≤ M.card^2 at hD
  let T := I \ D
  refine ⟨T,sdiff_subset.trans sI,?_,M,hM,p,S,?_⟩
  · have hh := card_le_card_sdiff_add_card (s:=I) (t:=D)
    change I.card ≤ T.card+D.card at hh
    have h2 := Nat.pow_le_pow_left hM 2
    omega
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_sdiff.mp hi
    exact ⟨hp i hi,sub i hi,size i hi,inj i hi,im i hi,by
      apply Classical.byContradiction
      intro hn
      exact hd (mem_filter.mpr ⟨hi,hn⟩)⟩

end
end Erdos132
