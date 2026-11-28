import Erdos132.AcuteChain
import Erdos132.AnchorLists

namespace Erdos132
open Finset
noncomputable section
open Classical

def AcuteChain.subseq {X} (H : AcuteChain X) {L : ℕ} (idx : ℕ → ℕ)
    (ord : StrictMonoOn idx (range L : Finset ℕ)) (valid : ∀ i<L,idx i<H.ell) :
    AcuteChain X where
  ell := L
  P i := H.P (idx i)
  mem i hi := H.mem _ (valid i hi)
  reMono := H.reMono.comp ord (fun i hi => mem_range.mpr (valid i (mem_range.mp hi)))
  imMono := H.imMono.comp ord (fun i hi => mem_range.mpr (valid i (mem_range.mp hi)))
  turn i j k ij jk hk := H.turn _ _ _ (ord (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) ij)
    (ord (mem_range.mpr (by omega)) (mem_range.mpr hk) jk) (valid k hk)

private theorem rise_both {a b c : ℂ} (r : a.re≤b.re) (rr : b.re<c.re)
    (s : a.im≤b.im) (ss : b.im<c.im) : dist a b<dist a c := by
  have x : (a.re-b.re)^2<(a.re-c.re)^2 := by
    rw [←neg_sq (a.re-b.re),←neg_sq (a.re-c.re)]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have y : (a.im-b.im)^2<(a.im-c.im)^2 := by
    rw [←neg_sq (a.im-b.im),←neg_sq (a.im-c.im)]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by rw [←euclidSq_eq,←euclidSq_eq]; exact add_lt_add x y)

theorem AcuteChain.far_right {X} (H : AcuteChain X) {a b c} (ab : a≤b) (bc : b<c) (lim : c<H.ell) :
    dist (H.P a) (H.P b)<dist (H.P a) (H.P c) := by
  have ma := mem_range.mpr (by omega : a<H.ell)
  have mb := mem_range.mpr (by omega : b<H.ell)
  exact rise_both (H.reMono.monotoneOn ma mb ab) (H.reMono mb (mem_range.mpr lim) bc)
    (H.imMono.monotoneOn ma mb ab) (H.imMono mb (mem_range.mpr lim) bc)

theorem AcuteChain.far_left {X} (H : AcuteChain X) {a b c} (ab : a<b) (bc : b≤c) (lim : c<H.ell) :
    dist (H.P c) (H.P b)<dist (H.P c) (H.P a) := by
  have ma := mem_range.mpr (by omega : a<H.ell)
  have mb := mem_range.mpr (by omega : b<H.ell)
  have proof := rise_both (a:= -H.P c) (b:= -H.P b) (c:= -H.P a)
    (by simpa using H.reMono.monotoneOn mb (mem_range.mpr lim) bc)
    (by simpa using H.reMono ma mb ab)
    (by simpa using H.imMono.monotoneOn mb (mem_range.mpr lim) bc)
    (by simpa using H.imMono ma mb ab)
  simpa using proof

theorem area_of_line {a b c : ℂ} {u v w : ℝ} (nonzero : u≠0 ∨ v≠0)
    (x : u*a.re+v*a.im+w=0) (y : u*b.re+v*b.im+w=0) (z : u*c.re+v*c.im+w=0) :
    area a b c=0 := by
  rcases nonzero with h|h
  · have eq : u*area a b c=0 := by
      dsimp [area]
      linear_combination (c.im-a.im)*(y-x)-(b.im-a.im)*(z-x)
    exact (mul_eq_zero.mp eq).resolve_left h
  · have eq : v*area a b c=0 := by
      dsimp [area]
      linear_combination (b.re-a.re)*(z-x)-(c.re-a.re)*(y-x)
    exact (mul_eq_zero.mp eq).resolve_left h

/-- A nonconstant affine equation contains at most two chain indices. -/
theorem AcuteChain.line_count {X} (H : AcuteChain X) (u v w : ℝ) (nz : u≠0 ∨ v≠0) :
    ((range H.ell).filter (fun i => u*(H.P i).re+v*(H.P i).im+w=0)).card ≤ 2 := by
  let I := (range H.ell).filter (fun i => u*(H.P i).re+v*(H.P i).im+w=0)
  apply Nat.le_of_not_gt; intro many
  let e := I.orderEmbOfCardLe (show 3≤I.card from many)
  have h (i : Fin 3) := mem_filter.mp (show e i∈I from I.orderEmbOfCardLe_mem _ _)
  have turn := H.turn _ _ _ (e.strictMono (by decide : (0:Fin 3)<1))
    (e.strictMono (by decide : (1:Fin 3)<2)) (mem_range.mp (h 2).1)
  exact turn.ne' (area_of_line nz (h 0).2 (h 1).2 (h 2).2)

def slope (p q : ℂ) := (q.im-p.im)/(q.re-p.re)
theorem slope_symm (p q : ℂ) : slope p q=slope q p := by
  unfold slope
  conv_rhs => rw [←neg_sub q.im p.im,←neg_sub q.re p.re,neg_div_neg_eq]

theorem AcuteChain.slopes {X} (H : AcuteChain X) {i j k} (ij : i<j) (jk : j<k) (lim : k<H.ell) :
    slope (H.P i) (H.P j)<slope (H.P j) (H.P k) := by
  have x1 := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) ij
  have x2 := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr lim) jk
  apply (div_lt_div_iff₀ (sub_pos.mpr x1) (sub_pos.mpr x2)).mpr
  have h := H.turn i j k ij jk lim
  dsimp [area] at h
  linarith

/-- The first s vertices of each width-2s block. For the early rank budget
each such interval is padded by one width-s interval on each side. -/
def central (P : ℕ → ℂ) (s i : ℕ) := (block s (2*i)).image P

theorem central_inside {s i b ell : ℕ} (hi : i<b) (full : b*(2*s)≤ell) :
    block s (2*i) ⊆ range ell := by
  apply block_in
  have h := Nat.mul_le_mul_right s (show 2*i+1≤2*b by omega)
  nlinarith only [h,full]

theorem central_before {s i j x y} (lt : i<j) (hx : x∈block s (2*i)) (hy : y∈block s (2*j)) : x<y := by
  have hi := (mem_Ico.mp hx).2
  have hj := (mem_Ico.mp hy).1
  exact hi.trans_le ((Nat.mul_le_mul_right s (show 2*i+1≤2*j by omega)).trans hj)

theorem central_disjoint {X} (H : AcuteChain X) {s b i j} (hi : i<b) (hj : j<b)
    (full : b*(2*s)≤H.ell) (diff : i≠j) : Disjoint (central H.P s i) (central H.P s j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,he⟩ := mem_image.mp hx
  obtain ⟨q,hq,hf⟩ := mem_image.mp hy
  have eq := H.injective (central_inside hi full hp) (central_inside hj full hq) (he.trans hf.symm)
  rcases lt_or_gt_of_ne diff with h|h
  · exact (central_before h hp hq).ne eq
  · exact (central_before h hq hp).ne eq.symm

theorem sample_order {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s)≤H.ell) :
    Nonempty (OrderedSamples (central H.P s) b s) := by
  let v := fun (i : ℕ) (u : Fin s) => 2*i*s+u.val
  have mem (i) (u : Fin s) : v i u∈block s (2*i) := by
    apply mem_Ico.mpr; simp only [v,Nat.add_mul]; omega
  have less (i) {u w : Fin s} (h : u<w) : v i u<v i w := Nat.add_lt_add_left h _
  refine ⟨⟨fun i u => H.P (v i u),?_,?_,?_,?_⟩⟩
  · intro i hi
    rw [central,card_image_of_injOn (H.injective.mono (by exact_mod_cast central_inside hi full)),card_block]
  · intro i hi; ext x
    constructor
    · intro hx; obtain ⟨u,_,e⟩ := mem_image.mp hx; exact mem_image.mpr ⟨_,mem i u,e⟩
    · intro hx
      obtain ⟨p,hp,e⟩ := mem_image.mp hx
      obtain ⟨lo,up⟩ := mem_Ico.mp hp
      rw [Nat.add_mul] at up
      let u : Fin s := ⟨p-2*i*s,by omega⟩
      have ev : v i u=p := by dsimp [v,u]; omega
      exact mem_image.mpr ⟨u,mem_univ _,(congrArg H.P ev).trans e⟩
  · intro i hi a b c d e f ab bc de ef
    exact mul_pos (H.turn _ _ _ (less i ab) (less i bc) (mem_range.mp (central_inside hi full (mem i c))))
      (H.turn _ _ _ (less i de) (less i ef) (mem_range.mp (central_inside hi full (mem i f))))
  · intro i hi j hj diff
    rcases lt_or_gt_of_ne diff with lt|lt
    · right
      intro p hp u w uw
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_left (less i uw) (central_before lt (mem i w) hq).le (mem_range.mp (central_inside hj full hq))
    · left
      intro p hp u w uw
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_right (central_before lt hq (mem i u)).le (less i uw) (mem_range.mp (central_inside hi full (mem i w)))

end
end Erdos132
