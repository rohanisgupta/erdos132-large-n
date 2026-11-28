import Erdos132.ChainGeometry

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem central_within (P : ℕ → ℂ) (s i : ℕ) :
    central P s i ⊆ (block (2*s) i).image P := by
  apply image_subset_image
  intro p hp
  obtain ⟨lo,up⟩ := mem_Ico.mp hp
  exact mem_Ico.mpr ⟨by nlinarith only [lo],by nlinarith only [up,Nat.zero_le s]⟩

private theorem directed_chord {P : ℕ → ℂ} {s i : ℕ} {v : ℂ} (nz : v≠0)
    (chord : ∃ x ∈ central P s i, ∃ y ∈ central P s i, x-y=v) :
    ∃ a ∈ block s (2*i), ∃ b ∈ block s (2*i), a<b ∧ slope (P a) (P b)=v.im/v.re := by
  obtain ⟨x,hx,y,hy,he⟩ := chord
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have eq : slope (P b) (P a)=v.im/v.re := by rw [←he]; rfl
  rcases lt_trichotomy a b with h|h|h
  · exact ⟨a,ha,b,hb,h,(slope_symm ..).trans eq⟩
  · exact (nz (by rw [←he,h,sub_self])).elim
  · exact ⟨b,hb,a,ha,h,eq⟩

theorem chord_once {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s)≤H.ell) (v : ℂ) (nz : v≠0) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, ∃ y ∈ central H.P s i, x-y=v)).card≤1 := by
  let I := (range b).filter (fun i => ∃ x ∈ central H.P s i, ∃ y ∈ central H.P s i, x-y=v)
  have no {i j} (hi : i∈I) (hj : j∈I) (ij : i<j) : False := by
    obtain ⟨a,ha,c,hc,ac,sl₁⟩ := directed_chord nz (mem_filter.mp hi).2
    obtain ⟨d,hd,e,he,de,sl₂⟩ := directed_chord nz (mem_filter.mp hj).2
    have cd := central_before ij hc hd
    have lim := mem_range.mp (central_inside (mem_range.mp (mem_filter.mp hj).1) full he)
    have sep := (H.slopes ac cd (de.trans lim)).trans (H.slopes cd de lim)
    exact sep.ne (sl₁.trans sl₂.symm)
  exact card_le_one.mpr (fun i hi j hj => (lt_trichotomy i j).elim (fun h => (no hi hj h).elim)
    (fun h => h.elim id (fun h => (no hj hi h).elim)))

theorem central_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s)≤H.ell) (p : ℂ → Prop) :
    (((range b).biUnion (central H.P s)).filter p).card ≤ ((range H.ell).filter (fun i => p (H.P i))).card := by
  apply le_trans _ (card_image_le (f:=H.P) (s:=(range H.ell).filter (fun i => p (H.P i))))
  apply card_le_card
  intro x hx
  obtain ⟨h,px⟩ := mem_filter.mp hx
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  exact mem_image_of_mem H.P (mem_filter.mpr ⟨central_inside (mem_range.mp hi) full hj,px⟩)

theorem central_bisector {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s)≤H.ell)
    (a d : ℂ) (diff : a≠d) :
    (((range b).biUnion (central H.P s)).filter (fun x => dist x a=dist x d)).card ≤ 2 := by
  have nz : 2*(d.re-a.re)≠0 ∨ 2*(d.im-a.im)≠0 := by
    by_contra! h
    exact diff (Complex.ext (by linarith [h.1]) (by linarith [h.2]))
  apply (central_indices H s b full (fun x => dist x a=dist x d)).trans
  apply le_trans _ (H.line_count _ _ (a.re^2+a.im^2-d.re^2-d.im^2) nz)
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have eq : euclidSq (H.P i) a=euclidSq (H.P i) d := by rw [euclidSq_eq,euclidSq_eq,he]
  exact mem_filter.mpr ⟨hi,by dsimp [euclidSq] at eq; linear_combination eq⟩

theorem hit_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s)≤H.ell) (f : Quad) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, f.atPoint x=0)).card ≤
      ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card := by
  let D := (range b).filter (fun i => ∃ x ∈ central H.P s i, f.atPoint x=0)
  have ex (i) (hi : i∈D) : ∃ j ∈ block s (2*i), f.atPoint (H.P j)=0 := by
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hi).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨j,hj,h⟩
  choose! j mem onL using ex
  apply card_le_card_of_injOn j
  · intro i hi; exact mem_filter.mpr ⟨central_inside (mem_range.mp (mem_filter.mp hi).1) full (mem i hi),onL i hi⟩
  · intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((central_before h (mem x hx) (mem y hy)).ne he).elim
    · exact h
    · exact ((central_before h (mem y hy) (mem x hx)).ne he.symm).elim

end
end Erdos132
