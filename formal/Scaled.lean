import formal.Strip
namespace HP
open Pilot
noncomputable section

def Easy (h a : List ℝ) (D : ℝ) : Prop :=
  0 < D ∧ (∀ x ∈ a, 0 ≤ x ∧ x ≤ D) ∧
  (16*D^2 ≤ energy a ∨ ∀ b ∈ h, 15*D ≤ 2*b)

theorem stripScaled (h a : List ℝ) (t : ℝ) (hl : h.length ≤ 4)
    (hp : ∀ x ∈ h, 0 ≤ x) (hc : (h.length:ℝ) * energy (h++a) ≤ t^2)
    (easy : Easy h a (t-h.sum)) :
    2^(h.length+1) * avg (h++a) (win t) 0 ≤ 1 := by
  let D := t-h.sum
  let r := D⁻¹
  obtain ⟨hd,cap,gap⟩ := easy
  have hr : 0 < r := inv_pos.mpr hd
  have one : r*(t-h.sum) = 1 := inv_mul_cancel₀ hd.ne'
  let u := h.map (r*·)
  let v := a.map (r*·)
  have uh : u.length=h.length := List.length_map _
  have mass : (u.length:ℝ) * energy (u++v) ≤ (r*t)^2 := by
    rw [uh]
    unfold u v
    rw [← List.map_append,scaleEnergy,mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have hp' : ∀ x ∈ u, 0 ≤ x := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg hr.le (hp _ hb)
  have cap' : ∀ x ∈ v, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact ⟨mul_nonneg hr.le (cap _ hb).1,
      (mul_le_mul_of_nonneg_left (cap _ hb).2 hr.le).trans_eq one⟩
  have gap' : 16 ≤ energy v ∨ ∀ b ∈ u, 16 ≤ 1+2*b := by
    rcases gap with gap|gap
    · left
      have eq := congrArg (fun z => (z:ℝ)^2) one
      dsimp only at eq
      unfold v
      rw [scaleEnergy]
      linarith only [eq,mul_le_mul_of_nonneg_left gap (sq_nonneg r)]
    · right
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      linarith only [one,mul_le_mul_of_nonneg_left (gap _ hb) hr.le]
  have aux (s : ℝ) (l : List ℝ) : (l.map (s*·)).sum = s*l.sum := by
    induction l with
    | nil => simp
    | cons b l ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]
  have sum : u.sum = r*h.sum := aux r h
  have h1 := strip u v (r*t) 16 (by omega) hp' cap' (by linarith) mass le_rfl gap'
  rw [uh] at h1
  rw [← scaleProb (h++a) r hr t 0,mul_zero,List.map_append]
  exact h1

end
end HP
