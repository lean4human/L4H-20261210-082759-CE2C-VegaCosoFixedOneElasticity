-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Factorization.VegaCoso.Elasticity

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rintro ⟨R, hR⟩
  obtain ⟨p, shorter, longer, hs, hl, hsp, hlp, hslen, hbound⟩ :=
    VegaCoso.two_atomic_factorizations_real (max R 0)
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hshorter : 0 < shorter.length := by omega
  have hlongerReal : (0 : ℝ) < (longer.length : ℝ) :=
    (mul_nonneg htwo (le_max_right R 0)).trans_lt hbound
  have hlonger : 0 < longer.length := by exact_mod_cast hlongerReal
  have hle : (longer.length : ℝ) ≤ 2 * R := by
    have hslenReal : (shorter.length : ℝ) = 2 := by exact_mod_cast hslen
    rw [← hslenReal]
    exact hR p shorter longer hs hl hsp hlp hshorter hlonger
  have hlt : 2 * R < (longer.length : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left R 0) htwo).trans_lt hbound
  exact (not_lt_of_ge hle) hlt
