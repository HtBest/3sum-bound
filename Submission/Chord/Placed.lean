/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Rates
import Submission.Curve.Boundary

noncomputable section
namespace Boost.Chord
open scoped Classical
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

set_option maxHeartbeats 2400000

namespace PlacedProof

private def layout (a b c i j k m d s t v w : ℝ) : Pattern :=
  ⟨w/d, ⟨s/d,i/d,a*i/m,(b+c-a)*d/(2*m)⟩,
    ⟨t/d,j/d,b*j/m,(c+a-b)*d/(2*m)⟩, ⟨v/d,k/d,c*k/m,(a+b-c)*d/(2*m)⟩⟩

private theorem identify (a b c i j k m d s t v w x y : ℝ)
    (hd : 0 < d) (hm : 0 < m) (mass : m = a*i+b*j+c*k)
    (hs : sides x y 1 = s/d) (ht : sides y 1 x = t/d) (hv : sides 1 x y = v/d)
    (total : w/d = s/d+t/d+v/d-2)
    (ei : i/d = 2*(s/d)-w/d) (ej : j/d = 2*(t/d)-w/d) (ek : k/d = 2*(v/d)-w/d) :
    measures a b c x y = layout a b c i j k m d s t v w := by
  have den : a*(i/d)+b*(j/d)+c*(k/d) = m/d := by rw [mass]; ring
  unfold measures layout
  dsimp only
  rw [hs, ht, hv, ← total, ← ei, ← ej, ← ek, den]
  congr 2 <;> field_simp <;> ring

private theorem ruleOfLayout (a b c i j k m d s t v w : ℝ)
    (hab : c < a+b) (hbc : a < b+c) (hca : b < c+a)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hd : 0 < d) (hm : 0 < m)
    (mass : m = a*i+b*j+c*k) (hw : 0 < w/d) (total : w/d = s/d+t/d+v/d-2)
    (ei : i/d = 2*(s/d)-w/d) (ej : j/d = 2*(t/d)-w/d) (ek : k/d = 2*(v/d)-w/d) :
    let T := layout a b c i j k m d s t v w
    Rule T.e T.i T.j T.k := by
  dsimp only [layout]
  refine ⟨hw,total,?_,ei,ej,ek,by positivity,by positivity,by positivity,?_,?_,?_,?_,?_,?_⟩
  · rw [← add_div, ← add_div, ← mass, div_self hm.ne']
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · exact div_pos (mul_pos (sub_pos.mpr hbc) hd) (by positivity)
  · exact div_pos (mul_pos (sub_pos.mpr hca) hd) (by positivity)
  · exact div_pos (mul_pos (sub_pos.mpr hab) hd) (by positivity)

private theorem estimate (a b c i j k m d s t v w r X Y Z l q g p u h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hs : 4*r*s^2 = i*X) (ht : 4*r*t^2 = j*Y) (hv : 4*r*v^2 = k*Z)
    (hl : l = j*k*p^2*b*c+k*i*u^2*c*a+i*j*h^2*a*b)
    (hq : q = X*b*c+Y*c*a+Z*a*b-r*w*((a+b+c)^2-2*(a^2+b^2+c^2)))
    (cert : 0 ≤ 4*(a*b*c)*m*r*g^2-l*q) :
    let T := layout a b c i j k m d s t v w
    var T.e T.i T.j T.k * (p^2/T.i.m+u^2/T.j.m+h^2/T.k.m) ≤ (g/d)^2 := by
  let T := layout a b c i j k m d s t v w
  have energy : var T.e T.i T.j T.k = i*j*k*q/(4*r*m^2*d^2) := by
    have hr' : 0 < 4*r := by positivity
    dsimp only [T, layout, var]
    rw [div_pow, div_pow, div_pow, (eq_div_iff hr'.ne').mpr (show s^2*(4*r) = i*X by rw [mul_comm,hs]),
      (eq_div_iff hr'.ne').mpr (show t^2*(4*r) = j*Y by rw [mul_comm,ht]),
      (eq_div_iff hr'.ne').mpr (show v^2*(4*r) = k*Z by rw [mul_comm,hv]), hq]
    field_simp
    ring
  have dual : p^2/T.i.m+u^2/T.j.m+h^2/T.k.m = m*l/(a*b*c*i*j*k) := by
    dsimp only [T, layout]
    rw [hl]
    field_simp
  change var T.e T.i T.j T.k * (p^2/T.i.m+u^2/T.j.m+h^2/T.k.m) ≤ (g/d)^2
  rw [energy, dual]
  calc
    _ = l*q/(4*(a*b*c)*m*r*d^2) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), div_pow]
      apply (sub_nonneg.mp cert).trans_eq
      field_simp

private theorem slackSuffices (A eps V W : ℝ) (cert : V*W ≤ (A+eps)^2) (hW : 0 < W) :
    V-A^2/W ≤ eps*(2*A+eps)/W := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hW]
  linarith only [cert]

private theorem radial (x y z p q r i j k A g V : ℝ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hp : 0 < p) (hA : 0 ≤ A)
    (cert : 0 < p^2/i+q^2/j+r^2/k → V-A^2/(p^2/i+q^2/j+r^2/k) ≤ g)
    (bound : i*x^2+j*y^2+k*z^2 ≤ V-g) :
    p*x+q*y+r*z ≤ A := by
  let W := p^2/i+q^2/j+r^2/k
  have hW : 0 < W := by unfold W; positivity
  have cauchy : (p*x+q*y+r*z)^2 ≤ (i*x^2+j*y^2+k*z^2)*W := by
    unfold W
    field_simp
    linarith only [mul_nonneg hi.le (sq_nonneg (k*z*q-j*y*r)),
      mul_nonneg hj.le (sq_nonneg (i*x*r-k*z*p)), mul_nonneg hk.le (sq_nonneg (j*y*p-i*x*q))]
  have aux : V-g ≤ A^2/W := sub_le_comm.mp (cert hW)
  have sq := cauchy.trans ((le_div_iff₀ hW).mp (bound.trans aux))
  nlinarith only [sq,hA]

private theorem realize (saved : Saved) {h : Rates} (sound : Sound h)
    {X : Type} [MetricSpace X] [CompleteSpace X] (P : SpectralPlacementPrices ℚ X)
    (hX : CATZero X) (A B C : X) (diag : P.diagonal {A,B,C} ≤ 1)
    (T : Pattern) (rule : Rule T.e T.i T.j T.k)
    (hi : dist B C ≤ T.i.s) (hj : dist C A ≤ T.j.s) (hk : dist A B ≤ T.k.s)
    (sj : T.j.s ≤ 1) (sk : T.k.s ≤ 1)
    (g : ℝ) (ready : g ≤ 0 ∨ Reach T.e g T.i T.j T.k)
    (bound : 0 < (h.u:ℝ)^2/T.i.m+(h.v:ℝ)^2/T.j.m+(h.w:ℝ)^2/T.k.m →
      savedBy h.l h.m h.u h.v h.w h.K T ≤ g) :
    ∃ o : X, h.l*dist C A+h.m*dist A B +
      (h.u*dist o A+h.v*dist o B+h.w*dist o C) ≤ h.K := by
  obtain ⟨o,ho⟩ := saved P hX A B C rule ready diag hi hj hk
  have high : (h.l:ℝ)+h.m < h.K := by exact_mod_cast sound.high
  have price : h.l*T.j.s+h.m*T.k.s ≤ (h.l:ℝ)+h.m :=
    add_le_add (mul_le_of_le_one_right (by positivity) sj) (mul_le_of_le_one_right (by positivity) sk)
  have main := radial (dist o A) (dist o B) (dist o C) h.u h.v h.w T.i.m T.j.m T.k.m
    (h.K-(h.l*T.j.s+h.m*T.k.s)) g (var T.e T.i T.j T.k)
    (by rw [rule.mi]; exact mul_pos rule.ui (add_pos rule.fj rule.fk))
    (by rw [rule.mj]; exact mul_pos rule.uj (add_pos rule.fi rule.fk))
    (by rw [rule.mk']; exact mul_pos rule.uk (add_pos rule.fi rule.fj))
    (by exact_mod_cast sound.u) (sub_nonneg.mpr (price.trans high.le)) bound ho
  refine ⟨o, ?_⟩
  exact (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg h.l))
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg h.m))) _).trans (by linarith only [main])

private theorem scaled (x y z d : ℝ) (hd : 0 < d) :
    sides (x/d) (y/d) (z/d) = sides x y z := by
  unfold sides
  rw [← add_div, ← add_div, div_mul_div_comm, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_pos hd hd).ne']

private theorem axis (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let d := (y+z)*(x+z)*(x+y)
    let u := x+y+z
    let s := u*x*(y+z)
    s/d = x/((x+y)*(x+z))*u ∧ s/d ≤ 1 ∧ 0 < u*(y+z)-y*z ∧ sides x y z = s/d := by
  dsimp only
  refine ⟨by field_simp, (div_le_one (by positivity)).mpr ?_, ?_, ?_⟩
  · linarith only [mul_nonneg hy.le (mul_nonneg hz.le (add_pos hy hz).le)]
  · nlinarith only [mul_pos hx (add_pos hy hz), sq_nonneg y, sq_nonneg z, mul_pos hy hz]
  · unfold sides; field_simp; ring

end PlacedProof

open PlacedProof

set_option maxHeartbeats 5000000 in
theorem placed (saved : Saved) : Placed := by
  intro h sound coupon X _ _ P hX A B C diag h₀ h₁ h₂ cop
  obtain ⟨x,y,z,hx,hy,hz,one,bx,byy,bz⟩ :=
    Curve.boundary dist_nonneg dist_nonneg dist_nonneg h₀ h₁ h₂ cop
  let u := x+y+z
  let d := (y+z)*(x+z)*(x+y)
  let a := u*(y+z)-y*z
  let b := u*(x+z)-x*z
  let c := u*(x+y)-x*y
  let i := 2*x*a
  let j := 2*y*b
  let k := 2*z*c
  let m := h.a*i+h.b*j+h.c*k
  let r := a*b*c
  let s := u*x*(y+z)
  let t := u*y*(x+z)
  let v := u*z*(x+y)
  let w := 2*x*y*z
  let l := j*k*(h.u:ℝ)^2*h.b*h.c+k*i*(h.v:ℝ)^2*h.c*h.a+i*j*(h.w:ℝ)^2*h.a*h.b
  let q := 2*(b*c*u^2*x*(y+z)^2*h.b*h.c+c*a*u^2*y*(x+z)^2*h.c*h.a+
    a*b*u^2*z*(x+y)^2*h.a*h.b)-r*w*(((h.a:ℝ)+h.b+h.c)^2-
      2*((h.a:ℝ)^2+(h.b:ℝ)^2+(h.c:ℝ)^2))
  have hd : 0 < d := by unfold d; positivity
  have hs : dist B C ≤ s/d ∧ s/d ≤ 1 ∧ 0 < a ∧ sides (x/z) (y/z) 1 = s/d := by
    obtain ⟨e,le,pos,eq⟩ := axis x y z hx hy hz
    rw [one,mul_one,← one] at e
    have sc := scaled x y z z hz
    rw [div_self hz.ne'] at sc
    exact ⟨bx.trans_eq e.symm,le,pos,sc.trans eq⟩
  have ht : dist C A ≤ t/d ∧ t/d ≤ 1 ∧ 0 < b ∧ sides (y/z) 1 (x/z) = t/d := by
    obtain ⟨e,le,pos,eq⟩ := axis y x z hy hx hz
    rw [add_comm y x,mul_comm (x+z) (y+z)] at e le eq
    rw [add_comm y x] at pos
    rw [one,mul_one,← one] at e
    have sc := scaled y z x z hz
    rw [div_self hz.ne', show sides y z x = sides y x z by
      unfold sides; rw [mul_comm z x, mul_comm (y+z) (y+x)]] at sc
    exact ⟨byy.trans_eq e.symm,le,pos,sc.trans eq⟩
  have hv : dist A B ≤ v/d ∧ v/d ≤ 1 ∧ 0 < c ∧ sides 1 (x/z) (y/z) = v/d := by
    obtain ⟨e,le,pos,eq⟩ := axis z x y hz hx hy
    rw [show z+x+y = x+y+z by ring,add_comm z y,add_comm z x,
      show (x+y)*(y+z)*(x+z) = d by unfold d; ring] at e le eq
    rw [show z+x+y = x+y+z by ring] at pos
    rw [one,mul_one,← one] at e
    have sc := scaled z x y z hz
    rw [div_self hz.ne'] at sc
    exact ⟨bz.trans_eq e.symm,le,pos,sc.trans eq⟩
  have ha := hs.2.2.1
  have hb := ht.2.2.1
  have hc := hv.2.2.1
  have hi : 0 < i := by unfold i; positivity
  have hj : 0 < j := by unfold j; positivity
  have hk : 0 < k := by unfold k; positivity
  have pa : 0 < (h.a:ℝ) := by exact_mod_cast sound.a
  have pb : 0 < (h.b:ℝ) := by exact_mod_cast sound.b
  have pc : 0 < (h.c:ℝ) := by exact_mod_cast sound.c
  have hm : 0 < m := by unfold m; positivity
  have hr : 0 < r := by unfold r; positivity
  have total : w/d = s/d+t/d+v/d-2 := by
    field_simp
    unfold w s t v d u
    ring
  have hw : 0 < w/d := by unfold w; positivity
  have ei : i/d = 2*(s/d)-w/d := by field_simp; unfold i a s w; ring
  have ej : j/d = 2*(t/d)-w/d := by field_simp; unfold j b t w; ring
  have ek : k/d = 2*(v/d)-w/d := by field_simp; unfold k c v w; ring
  have idT := identify h.a h.b h.c i j k m d s t v w (x/z) (y/z) hd hm rfl
    hs.2.2.2 ht.2.2.2 hv.2.2.2 total ei ej ek
  have rule := ruleOfLayout h.a h.b h.c i j k m d s t v w
    (by exact_mod_cast sound.ab) (by exact_mod_cast sound.bc) (by exact_mod_cast sound.ca)
    hi hj hk hd hm rfl hw total ei ej ek
  have finish := realize saved sound P hX A B C diag _ rule hs.1 ht.1 hv.1 ht.2.1 hv.2.1
  rcases coupon x y z hx hy hz with ⟨eps,cert,reach⟩ | direct
  case inr =>
    unfold near at direct
    rw [idT] at direct
    exact finish _ (.inr direct) (fun _ => le_rfl)
  let T := layout h.a h.b h.c i j k m d s t v w
  refine finish (slack h.l h.m h.u h.v h.w h.K eps T.i T.j T.k) ?_ ?_
  · rcases reach with zero | loc
    · left; simp [slack, zero]
    · right
      unfold localize at loc
      rw [idT] at loc
      exact loc
  let g := (h.K+eps)*d-h.l*u*y*(x+z)-h.m*u*z*(x+y)
  have H := estimate h.a h.b h.c i j k m d s t v w r (2*b*c*u^2*x*(y+z)^2)
    (2*c*a*u^2*y*(x+z)^2) (2*a*b*u^2*z*(x+y)^2) l q g h.u h.v h.w
    pa pb pc hi hj hk hm hd hr (by unfold r i s; ring) (by unfold r j t; ring)
    (by unfold r k v; ring) rfl (by unfold q; ring) cert
  have shift : g/d = h.K-(h.l*(t/d)+h.m*(v/d))+eps := by
    field_simp
    unfold g t v
    ring
  rw [shift] at H
  exact slackSuffices _ eps _ _ H

end Boost.Chord
