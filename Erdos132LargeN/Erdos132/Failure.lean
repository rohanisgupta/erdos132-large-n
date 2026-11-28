import Erdos132.Section4

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem lengths_mem {X Y : Finset ℂ} {p q : ℂ} (hp : p ∈ X) (hq : q ∈ Y) :
    dist p q ∈ lengths X Y := mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

theorem labels_mono {A B X Y : Finset ℂ} (a : A ⊆ X) (b : B ⊆ Y) :
    lengths A B ⊆ lengths X Y := image_subset_image (product_subset_product a b)

theorem sq_image (X Y : Finset ℂ) : sqLengths X Y=(lengths X Y).image (·^2) := by
  simp [sqLengths,lengths,sqDist,image_image,Function.comp_def]

private theorem equidistant_small {X : Finset ℂ} {d : ℝ} {a b : ℂ} (ha : a ∈ X) (hb : b ∈ X)
    (hn : a≠b) (all : ∀ p ∈ X, ∀ q ∈ X, p≠q → dist p q=d) : X.card ≤ 4 := by
  let S := (X.erase a).erase b
  let f := fun x : ℂ => x-a
  have rad (y) (hy : y∈S.image f) : ‖y‖=d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨_,hx⟩ := mem_erase.mp hx
    obtain ⟨nz,hx⟩ := mem_erase.mp hx
    exact all x hx a ha nz
  have pin := circle_degree (S.image f) d rad (b-a) (sub_ne_zero.mpr hn.symm) (d^2)
  have eq : (S.image f).filter (fun y => sqDist (b-a) y=d^2)=S.image f := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨nz,hx⟩ := mem_erase.mp hx
    simp only [sqDist,f,dist_sub_right,all b hb x (mem_erase.mp hx).2 nz.symm])
  rw [eq,card_image_of_injective S (sub_left_injective)] at pin
  have cb := card_erase_of_mem (mem_erase.mpr ⟨hn.symm,hb⟩ : b∈X.erase a)
  have ca := card_erase_of_mem ha
  change ((X.erase a).erase b).card ≤ 2 at pin
  omega

theorem two_labels (X : Finset ℂ) (large : 5≤X.card) : 1<(distances X).card := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (by omega : 1<X.card)
  have lab {p q : ℂ} (hp : p∈X) (hq : q∈X) (ne : p≠q) : dist p q ∈ distances X :=
    mem_erase.mpr ⟨dist_ne_zero.mpr ne,lengths_mem hp hq⟩
  apply Nat.lt_of_not_ge
  intro le
  have all (p) (hp : p∈X) (q) (hq : q∈X) (ne : p≠q) :=
    card_le_one.mp le _ (lab hp hq ne) _ (lab ha hb hn)
  have c := equidistant_small ha hb hn all
  omega

private theorem multiplicity_sum (X : Finset ℂ) :
    ∑ t ∈ lengths X X, mult X t=X.sym2.card :=
  (card_eq_sum_card_fiberwise (f:=pairLength) (s:=X.sym2) (t:=lengths X X) (by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b => exact lengths_mem (mk_mem_sym2_iff.mp he).1 (mk_mem_sym2_iff.mp he).2)).symm

private theorem zero_mult (X : Finset ℂ) : X.card ≤ mult X 0 := by
  apply card_le_card_of_injOn (fun x => s(x,x))
  · intro x hx
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hx⟩,show dist x x=0 from dist_self x⟩
  · intro x _ y _ he
    simpa [Sym2.eq_iff] using he

/-- §3, consequences of failure before the long chain is extracted. The layer
is given along with its parent set, to retain the extreme-point property. -/
theorem failure_data (O : Outside) (X : Finset ℂ) (large : 5≤X.card) (bad : ¬conclusion X) :
    FailureCounts X ∧ 2*(distances X).card ≤ X.card ∧
    ∃ Y : Finset ℂ, Y ⊆ X ∧ X.card < 3*(layer Y).card := by
  let A := distances X
  have two : 1<A.card := two_labels X large
  have ne : A.Nonempty := card_pos.mp (by omega)
  let D := A.max' ne
  have dmem : D∈A := max'_mem _ _
  have rare := O.diameter X D dmem (fun t ht => le_max' A t ht)
  have popular (t) (ht : t ∈ A) (diff : t≠D) : X.card<mult X t :=
    lt_of_not_ge (fun hr => bad ⟨t,ht,D,dmem,diff,hr,rare⟩)
  let S := A.erase D
  have sc : S.card=A.card-1 := card_erase_of_mem dmem
  have rank : 2*A.card ≤ X.card := by
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<X.card)
    have hz : (0:ℝ)∈lengths X X := by simpa using lengths_mem ha ha
    have hd := (mem_erase.mp dmem).1
    have hm : 1 ≤ mult X D := by
      obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp (mem_erase.mp dmem).2
      apply card_pos.mpr
      exact ⟨s(x,y),mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp hp),he⟩⟩
    have lo := sum_floor S (mult X) (X.card+1) (fun t ht => popular t (mem_erase.mp ht).2 (mem_erase.mp ht).1)
    have eq := multiplicity_sum X
    rw [←sum_erase_add _ _ hz] at eq
    change (∑ t ∈ A, mult X t) + _ = _ at eq
    rw [←sum_erase_add _ _ dmem] at eq
    change (∑ t ∈ S, mult X t)+_+_= _ at eq
    rw [card_sym2,Nat.choose_two_right] at eq
    have div := Nat.div_mul_le_self ((X.card+1)*X.card) 2
    simp only [Nat.add_sub_cancel] at eq
    have sp : S.card+1=A.card := by omega
    have hz0 := zero_mult X
    apply Nat.le_of_mul_le_mul_right (c:=X.card+1) _ (by omega)
    nlinarith only [eq,div,lo,hm,hz0,congrArg (fun x => x*(X.card+1)) sp]
  have counts : FailureCounts X := by
    constructor
    · rw [sq_image]
      have c := pred_card_le_card_erase (s:=lengths X X) (a:=0)
      change (lengths X X).card-1 ≤ A.card at c
      exact card_image_le.trans (by omega)
    · refine ⟨D^2,?_⟩
      intro t ht hn hd
      rw [sq_image] at ht
      obtain ⟨d,hm,rfl⟩ := mem_image.mp ht
      have pop := popular d (mem_erase.mpr ⟨fun h => hn (by simp [h]),hm⟩) (fun h => hd (by rw [h]))
      apply pop.trans_le
      apply card_le_card
      intro e he
      obtain ⟨he,eq⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,congrArg (·^2) eq⟩
  refine ⟨counts,rank,?_⟩
  have sNe : S.Nonempty := card_pos.mp (by omega)
  let d := S.max' sNe
  have hd : d∈S := max'_mem _ _
  obtain ⟨nd,da⟩ := mem_erase.mp hd
  have order (t) (ht : t∈A) : t≤d ∨ t=D := by
    by_cases h : t=D
    · exact Or.inr h
    · exact Or.inl (le_max' S t (mem_erase.mpr ⟨h,ht⟩))
  have cut : 2*X.card<3*((layer X).card+(layer (X \ layer X)).card) :=
    lt_of_not_ge (fun h => (Nat.not_le_of_gt (popular d da nd))
      (O.layers X d D da dmem (lt_of_le_of_ne (le_max' A d da) nd) order h))
  by_cases h : X.card<3*(layer X).card
  · exact ⟨X,Subset.rfl,h⟩
  · exact ⟨X \ layer X,sdiff_subset,by omega⟩

end
end Erdos132
