import Erdos132.ChainGeometry

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Coefficients of the same quadratic in the coordinates p=o+v z. The six
values determine its six coefficients. -/
private def pullQuad (f : Quad) (o v : ℂ) : Quad :=
  let F := fun z : ℂ => f.atPoint (o+v*z)
  ⟨(F 1+F (-1))/2-F 0, F (1+Complex.I)-F 1-F Complex.I+F 0,
    (F Complex.I+F (-Complex.I))/2-F 0,
    (F 1-F (-1))/2,(F Complex.I-F (-Complex.I))/2,F 0⟩

set_option maxHeartbeats 1000000 in
private theorem pull_eval (f : Quad) (o v z : ℂ) :
    (pullQuad f o v).atPoint z=f.atPoint (o+v*z) := by
  simp [pullQuad,Quad.atPoint,Complex.mul_re,Complex.mul_im]; ring

private theorem undo (o v p : ℂ) (nz : v≠0) : o+v*((p-o)/v)=p := by
  field_simp [nz]

private theorem linear_count {X} (H : AcuteChain X) (o v : ℂ) (hn : v≠0) (a b c : ℝ)
    (nz : a≠0 ∨ b≠0 ∨ c≠0) :
    ((range H.ell).filter (fun i => a*((H.P i-o)/v).re+b*((H.P i-o)/v).im+c=0)).card≤2 := by
  let u := v⁻¹
  let A := a*u.re+b*u.im
  let B := b*u.re-a*u.im
  let C := c-A*o.re-B*o.im
  have form (p : ℂ) :
      a*((p-o)/v).re+b*((p-o)/v).im+c=A*p.re+B*p.im+C := by
    simp [A,B,C,u,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]; ring
  by_cases leading : a≠0 ∨ b≠0
  · have coeff : A≠0 ∨ B≠0 := by
      apply Classical.byContradiction; intro he
      push_neg at he
      obtain ⟨ha,hb⟩ := he
      change a*u.re+b*u.im=0 at ha
      change b*u.re-a*u.im=0 at hb
      have nonzero : u.re^2+u.im^2≠0 := by
        intro eq
        apply inv_ne_zero hn
        change u=0
        apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> nlinarith [sq_nonneg u.re,sq_nonneg u.im]
      rcases leading with h|h
      · exact (mul_ne_zero h nonzero) (by linear_combination u.re*ha-u.im*hb)
      · exact (mul_ne_zero h nonzero) (by linear_combination u.im*ha+u.re*hb)
    simpa only [form] using H.line_count A B C coeff
  · push_neg at leading
    obtain ⟨rfl,rfl⟩ := leading
    have nc : c≠0 := by tauto
    simp [nc]

/-- A nonzero quadratic containing a line has at most four chain vertices.
In coordinates with that line as real axis its equation factors as y times
an affine form. The bound is relative to the entire original chain. -/
theorem line_locus {X} (H : AcuteChain X) (f : Quad) (nonzero : ∃ p, f.atPoint p≠0)
    (line : f.hasLine) : ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card≤4 := by
  obtain ⟨o,v,nz,all⟩ := line
  let g := pullQuad f o v
  have axis (t : ℝ) : g.atPoint t=0 := by
    rw [show g=pullQuad f o v from rfl,pull_eval,mul_comm v]; exact all t
  have h0 := axis 0; have h1 := axis 1; have hm := axis (-1)
  simp [Quad.atPoint] at h0 h1 hm
  have xx : g.xx=0 := by linarith
  have x : g.x=0 := by linarith
  have factor (z : ℂ) : g.atPoint z=z.im*(g.xy*z.re+g.yy*z.im+g.y) := by
    simp [Quad.atPoint,xx,x,h0]; ring
  have eval (p : ℂ) : f.atPoint p=g.atPoint ((p-o)/v) := by rw [show g=pullQuad f o v from rfl,pull_eval,undo _ _ _ nz]
  have good : g.xy≠0 ∨ g.yy≠0 ∨ g.y≠0 := by
    apply Classical.byContradiction; intro h; push_neg at h
    obtain ⟨p,hp⟩ := nonzero
    exact hp (by rw [eval,factor,h.1,h.2.1,h.2.2]; ring)
  let z := fun i => (H.P i-o)/v
  let A := (range H.ell).filter fun i => (z i).im=0
  let B := (range H.ell).filter fun i => g.xy*(z i).re+g.yy*(z i).im+g.y=0
  have sub : (range H.ell).filter (fun i => f.atPoint (H.P i)=0) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    rw [eval,factor,mul_eq_zero] at eq
    exact eq.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
  have cA : A.card≤2 := by simpa [A,z] using linear_count H o v nz 0 1 0 (by simp)
  have cB : B.card≤2 := linear_count H o v nz _ _ _ good
  exact ((card_le_card sub).trans (card_union_le ..)).trans (by omega)

/-- A nonzero quadratic that contains a positive circle vanishes only on
that circle. Evaluating at four axis points and (3/5,4/5) determines its form. -/
theorem circle_locus (f : Quad) (nonzero : ∃ p, f.atPoint p≠0) (circ : f.hasCircle) :
    ∃ o : ℂ, ∃ R : ℝ, 0<R ∧ ∀ p, f.atPoint p=0 → dist p o=R := by
  obtain ⟨o,R,pos,all⟩ := circ
  let v := (R:ℂ)
  have vn : v≠0 := by dsimp [v]; exact_mod_cast pos.ne'
  let g := pullQuad f o v
  have unit (z : ℂ) (hz : ‖z‖=1) : g.atPoint z=0 := by
    rw [show g=pullQuad f o v from rfl,pull_eval]
    apply all
    simp [dist_eq_norm,v,hz,abs_of_pos pos]
  have h1 := unit 1 (by simp); have hm := unit (-1) (by simp)
  have hi := unit Complex.I (by simp); have hn := unit (-Complex.I) (by simp)
  let w : ℂ := ⟨3/5,4/5⟩
  have wn : ‖w‖=1 := by
    have h : ‖w‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply]; norm_num [w]
    nlinarith [norm_nonneg w]
  have hw := unit w wn
  norm_num [Quad.atPoint,w] at h1 hm hi hn hw
  have eq (z : ℂ) : g.atPoint z=g.xx*(‖z‖^2-1) := by
    have hxy : g.xy=0 := by linarith
    have hx : g.x=0 := by linarith
    have hy : g.y=0 := by linarith
    have hyy : g.yy=g.xx := by linarith
    have hk : g.k= -g.xx := by linarith
    simp [Quad.atPoint,hxy,hyy,hx,hy,hk,Complex.sq_norm,Complex.normSq_apply]; ring
  have eval (p : ℂ) : f.atPoint p=g.atPoint ((p-o)/v) := by
    rw [show g=pullQuad f o v from rfl,pull_eval,undo _ _ _ vn]
  have xx : g.xx≠0 := by
    intro h; obtain ⟨p,hp⟩ := nonzero; exact hp (by rw [eval,eq,h,zero_mul])
  refine ⟨o,R,pos,?_⟩
  intro p hp
  rw [eval,eq,mul_eq_zero] at hp
  have hs := hp.resolve_left xx
  have n : ‖(p-o)/v‖=1 := by nlinarith [norm_nonneg ((p-o)/v)]
  rw [norm_div,show ‖v‖=R by simp [v,abs_of_pos pos],div_eq_one_iff_eq pos.ne'] at n
  exact n

end
end Erdos132
