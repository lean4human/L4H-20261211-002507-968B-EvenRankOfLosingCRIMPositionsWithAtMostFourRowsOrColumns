import Target
import CrimBridge
import CrimTranspose

theorem wishpool_solution : wishpool_target_prop := by
  intro l hp hdim hl
  rcases hdim with hrows | hcols
  · exact CrimBridge.even_rank_rows l hp hrows hl
  · have he := CrimBridge.even_rank_rows (CrimTranspose.conjugate l hp)
      (CrimTranspose.conjugate_partition hp) (by simpa only [CrimTranspose.conjugate_length] using hcols)
      ((CrimTranspose.conjugate_losing hp).mp hl)
    have hswap : (l.headI : ℤ) - (l.length : ℤ) = -((l.length : ℤ) - (l.headI : ℤ)) := by
      omega
    simpa only [CrimTranspose.conjugate_length, CrimTranspose.conjugate_head,
      hswap, Int.natAbs_neg] using he
