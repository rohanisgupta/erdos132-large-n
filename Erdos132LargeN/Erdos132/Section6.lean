import Erdos132.AnchorLists

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem many_observers {A B : Finset ℂ} {s k J : ℕ} (cB : B.card=s) (hs : 0<s)
    (hJ : k+1 ≤ J) (big : 2*J^2<s) (good : (lengths A B).card ≤ k*s)
    (sz : ∀ p ∈ B, (pins A p).card=s) :
    ∃ p ∈ B, s ≤ J*(B.filter (fun q => q=p ∨ 3≤(pins A p ∩ pins A q).card)).card := by
  let sep := fun x y => (pins A x ∩ pins A y).card ≤ 2
  let H := B.powerset.filter fun (C : Finset ℂ) => (C:Set ℂ).Pairwise sep
  obtain ⟨C,hC,maximum⟩ := exists_max_image H card (show H.Nonempty from ⟨∅,by simp [H]⟩)
  obtain ⟨sub,ok⟩ := mem_filter.mp hC
  have sC := mem_powerset.mp sub
  have small : C.card<J := by
    apply Nat.lt_of_not_ge; intro h
    obtain ⟨T,subT,cT⟩ := exists_subset_card_eq h
    have cap := overlap_in T (pins A) (lengths A B) 2 (by
      intro x hx t ht
      obtain ⟨a,ha,he⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,sC (subT hx)⟩,(dist_comm a x).trans he⟩)
      (fun i hi j hj hn => ok (subT hi) (subT hj) hn)
    have floor := sum_floor T (fun x => (pins A x).card) s (fun x hx => (sz x (sC (subT hx))).ge)
    rw [cT] at floor cap
    nlinarith only [floor,cap,good,big,Nat.mul_le_mul_right s hJ]
  let N := fun p => B.filter fun q => q=p ∨ 3≤(pins A p ∩ pins A q).card
  have cover : B ⊆ C.biUnion N := by
    intro q hq
    by_cases hc : q∈C
    · exact mem_biUnion.mpr ⟨q,hc,mem_filter.mpr ⟨hq,Or.inl rfl⟩⟩
    apply Classical.byContradiction
    intro hn
    have hsep (p) (hp : p∈C) : sep q p := by
      have h : ¬3≤(pins A p ∩ pins A q).card := fun h => hn (mem_biUnion.mpr
        ⟨p,hp,mem_filter.mpr ⟨hq,Or.inr h⟩⟩)
      simp only [sep,inter_comm (pins A q)]
      omega
    have Hmem : insert q C ∈ H := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq sC),by
      rw [coe_insert]
      apply ok.insert_of_symmetric
      · intro x y h; simpa [sep,inter_comm] using h
      · intro y hy _; exact hsep y hy⟩
    have hh := maximum _ Hmem
    rw [card_insert_of_not_mem hc] at hh
    omega
  have ne : C.Nonempty := by
    obtain ⟨q,hq⟩ := card_pos.mp (cB ▸ hs : 0<B.card)
    obtain ⟨p,hp,_⟩ := mem_biUnion.mp (cover hq)
    exact ⟨p,hp⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image C (fun p => (N p).card) ne
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_cap _ _ _ hmax))
  rw [cB] at h
  exact ⟨p,sC hp,h.trans (Nat.mul_le_mul_right _ small.le)⟩

/-- §6, both anchor lists and all their Section 7 obligations. One listed
motion is chosen per distinct image of the selected observer. -/
theorem section6 {V b s k J F} (H : OrderedSamples V b s) (hs : 0<s) (hF : 2*s^6 ≤ F)
    (hJ : k+1≤J) (big : 2*J^2<s) : Anchors V b k s J F := by
  intro a ha
  obtain ⟨M,Z,cM,cZ,nz,one,rule⟩ := lists H hs a ha
  refine ⟨M,Z,cM.trans hF,cZ.trans hF,nz,?_⟩
  intro j hj good clean
  have sz (p) (hp : p ∈ V j) : (pins (V a) p).card=s := by
    have inj : Function.Injective (fun i => dist p (H.point a i)) :=
      (H.order a ha j hj good.1).elim (fun m => (m p hp).injective) (fun m => (m p hp).injective)
    rw [pin_enum (H.values a ha),card_image_of_injective _ inj]
    simp
  obtain ⟨p,hp,count⟩ := many_observers (H.card j hj) hs hJ big good.2 sz
  let N := (V j).filter fun q => q=p ∨ 3≤(pins (V a) p ∩ pins (V a) q).card
  have ex (q) (hq : q∈N) : ∃ g ∈ M, g.act p=q := by
    obtain ⟨hq,h|h⟩ := mem_filter.mp hq
    · exact ⟨1,one,by rw [h,Motion.act_one]⟩
    · exact rule j hj good.1 p hp q hq h (fun f hf => clean f hf p hp)
  choose! g listed image using ex
  let S := N.image g
  have inj : Set.InjOn g N := by
    intro x hx y hy eq
    exact (image x hx).symm.trans ((congrArg (fun v : Motion => v.act p) eq).trans (image y hy))
  have cS : S.card=N.card := card_image_of_injOn inj
  refine ⟨p,hp,S,?_,by rwa [cS],?_,?_⟩
  · intro v hv; obtain ⟨q,hq,rfl⟩ := mem_image.mp hv; exact listed q hq
  · intro u hu v hv eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact congrArg g ((image x hx).symm.trans (eq.trans (image y hy)))
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [image x hx]; exact (mem_filter.mp hx).1

end
end Erdos132
