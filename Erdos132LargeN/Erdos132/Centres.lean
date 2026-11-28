import Erdos132.Selection

namespace Erdos132
open Finset Motion
open scoped Pointwise
noncomputable section
open Classical

private theorem radius_pos {A : Finset ℂ} {o : ℂ} {R : ℝ} (two : 1<A.card)
    (onC : ∀ x ∈ A, dist x o=R) : 0<R := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp two
  rcases lt_or_eq_of_le ((dist_nonneg : 0 ≤ dist x o).trans_eq (onC x hx)) with h|h
  · exact h
  · have hx' := dist_eq_zero.mp ((onC x hx).trans h.symm)
    have hy' := dist_eq_zero.mp ((onC y hy).trans h.symm)
    exact (hn (hx'.trans hy'.symm)).elim

/-- If a nonconcentric pair were good, Pach–de Zeeuw on equally large subsets
would contradict the symbolic inequality C k³ G⁴ < s. -/
theorem centre_agreement {V : ℕ → Finset ℂ} {A : ℕ → Finset ℂ} {o : ℕ → ℂ} {R : ℕ → ℝ}
    {s G k C i j : ℕ} (large : C*k^3*G^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a b : ℂ) (r t : ℝ), a≠b → 0<r → 0<t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y b=t) → X.card^4 ≤ C*(lengths X Y).card^3)
    (gi : s ≤ G*(A i).card) (gj : s ≤ G*(A j).card)
    (si : A i ⊆ V i) (sj : A j ⊆ V j) (hdis : Disjoint (V i) (V j))
    (pi : 0<R i) (pj : 0<R j) (oi : ∀ x ∈ A i, dist x (o i)=R i)
    (oj : ∀ y ∈ A j, dist y (o j)=R j) (good : admissible V k s i j) : o i=o j := by
  apply Classical.byContradiction
  intro different
  let t := min (A i).card (A j).card
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (show t ≤ (A i).card from min_le_left ..)
  obtain ⟨Y,hY,cY⟩ := exists_subset_card_eq (show t ≤ (A j).card from min_le_right ..)
  have lower := pdz X Y (o i) (o j) _ _ different pi pj (hdis.mono (hX.trans si) (hY.trans sj))
    (cX.trans cY.symm) (fun x hx => oi x (hX hx)) (fun y hy => oj y (hY hy))
  have inc : lengths X Y ⊆ lengths (V i) (V j) :=
    image_subset_image (product_subset_product (hX.trans si) (hY.trans sj))
  have upper := Nat.mul_le_mul_left C (Nat.pow_le_pow_left ((card_le_card inc).trans good.2) 3)
  have st : s ≤ G*t := by
    rcases le_total (A i).card (A j).card with h|h
    · simpa [t,min_eq_left h] using gi
    · simpa [t,min_eq_right h] using gj
  rw [cX] at lower
  have h1 := Nat.pow_le_pow_left st 4
  have h2 := Nat.mul_le_mul_left (G^4) (lower.trans upper)
  have sp : 0<s := by omega
  have h3 := Nat.mul_lt_mul_of_pos_right large (show 0<s^3 by positivity)
  nlinarith only [h1,h2,h3]

/-- Assign a positive-radius circle to a positive fraction of the blocks. -/
theorem assign_circles (O : Outside) (V : ℕ → Finset ℂ) (b k s J Q F : ℕ)
    (hQ : Q=(k*J)^2) (hq : 0<Q) (hJ : 0<J) (large : 4096*Q^19*J<s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a ≠ d →
      (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (I : Finset ℕ) (sI : I ⊆ range b) (cI : b ≤ 2*I.card) (M : Finset Motion) (hM : M.card ≤ F)
    (p : ℕ → ℂ) (S : ℕ → Finset Motion)
    (ch : ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧ s ≤ J*(S i).card ∧
      Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
      (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i)) :
    ∃ T : Finset ℕ, T ⊆ range b ∧ b ≤ 4*T.card ∧
      ∀ i ∈ T, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ o : ℂ, ∃ r : ℝ,
        0<r ∧ ∀ x ∈ A, dist x o=r := by
  have pinj : Set.InjOn p I := by
    intro i hi j hj h
    apply Classical.byContradiction
    intro hn
    exact disjoint_left.mp (dis i (mem_range.mp (sI hi)) j (mem_range.mp (sI hj)) hn)
      (ch i hi).1 (h ▸ (ch j hj).1)
  let N := M⁻¹*M
  have cN : N.card ≤ F^2 := by
    have h := card_mul_le (s:=M⁻¹) (t:=M)
    simpa [N,pow_two] using h.trans (by simpa using Nat.mul_le_mul hM hM)
  let collision := fun i j => ¬Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) N
  have cap := collision_count I p N pinj (by
    intro a d hn
    apply le_trans _ (line a d hn)
    apply card_le_card_of_injOn p
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,sI hi,(ch i hi).1⟩,he⟩
    · exact pinj.mono (by intro x hx; exact (mem_filter.mp hx).1))
  let bad := fun i j => ¬admissible V k s i j ∨ collision i j
  have hnI : I.card ≤ b := by simpa using card_le_card sI
  have cb : 100*(blockPairs I bad).card < b^2 := by
    have sub : blockPairs I bad ⊆ blockPairs (range b) (fun i j => ¬admissible V k s i j) ∪
        blockPairs I collision := by
      intro q hq
      obtain ⟨hh,hz⟩ := mem_blockPairs.mp hq
      rcases hz with h|h
      · exact mem_union_left _ (mem_blockPairs.mpr ⟨product_subset_product sI sI hh,h⟩)
      · exact mem_union_right _ (mem_blockPairs.mpr ⟨hh,h⟩)
    have c := (card_le_card sub).trans (card_union_le ..)
    have bound := Nat.mul_le_mul (Nat.pow_le_pow_left cN 2) (Nat.mul_le_mul_left 3 hnI)
    have budget' := Nat.mul_lt_mul_of_pos_right budget (show 0<b by omega)
    change (blockPairs I collision).card ≤ _ at cap
    nlinarith only [c,few,cap,bound,budget',Nat.zero_le (F^4*b),
      Nat.zero_le (blockPairs (range b) (fun i j => ¬admissible V k s i j)).card]
  let D := I.filter fun i => ∀ j ∈ I, bad i j
  let T := I \ D
  have cm : D.card*I.card ≤ (blockPairs I bad).card := by
    convert few_missing I bad using 1
    congr 2
    ext i
    simp [D]
  have cT : b ≤ 4*T.card := by
    apply Nat.le_of_not_gt
    intro h
    have hh := card_le_card_sdiff_add_card (s:=I) (t:=D)
    change I.card ≤ T.card+D.card at hh
    have hd : b ≤ 4*D.card := by omega
    nlinarith only [Nat.mul_le_mul hd cI,cb,cm,Nat.zero_le (blockPairs I bad).card]
  refine ⟨T,sdiff_subset.trans sI,cT,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have partner : ∃ j ∈ I, ¬bad i j := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨j,hj,hg⟩ := partner
  have good : admissible V k s i j := by apply Classical.byContradiction; intro h; exact hg (Or.inl h)
  have noc : Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) N := by
    apply Classical.byContradiction; intro h; exact hg (Or.inr h)
  obtain ⟨_,si,ci,ai,vi,ri⟩ := ch i hi
  obtain ⟨_,sj,cj,_,vj,_⟩ := ch j hj
  obtain ⟨W,sw,cw,o,r,co⟩ := small_products O (S i) (S j) k J Q s hQ hq hJ large ci cj
    ((relative_count si sj _ _ _ _ vi vj noc).trans good.2) ri (p i)
  let A := W.image (fun u => u.act (p i))
  have ca : A.card=W.card := card_image_of_injOn (ai.mono (by exact_mod_cast sw))
  have onC : ∀ x ∈ A, dist x o=r := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact co u hu
  rw [←ca] at cw
  have twoA : 1<A.card := by
    apply Nat.lt_of_not_ge
    intro h
    have hh := Nat.mul_le_mul_left (4*Q^2*J) h
    omega
  exact ⟨A,fun x hx => by obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; exact vi u (sw hu),
    cw,o,r,radius_pos twoA onC,onC⟩

end
end Erdos132
