import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  obtain ⟨e, hfirst, hlast, hcoprime⟩ := conjecture 2 (by decide)
  have hindex : (1 : Fin 3) ≠ Fin.last 2 := by decide
  have hnotZero : (e (1 : Fin 3)).val ≠ 0 := by
    intro h
    have he : e (1 : Fin 3) = 0 := Fin.ext h
    exact (by decide : (1 : Fin 3) ≠ 0) (e.injective (he.trans hfirst.symm))
  have hnotTwo : (e (1 : Fin 3)).val ≠ 2 := by
    intro h
    have he : e (1 : Fin 3) = Fin.last 2 := Fin.ext h
    exact hindex (e.injective (he.trans hlast.symm))
  have hmiddle : e (1 : Fin 3) = 1 := by
    apply Fin.ext
    change (e (1 : Fin 3)).val = 1
    have hbound : (e (1 : Fin 3)).val < 3 := (e (1 : Fin 3)).isLt
    omega
  have hnext : finRotate 3 (1 : Fin 3) = Fin.last 2 :=
    (finRotate_apply (1 : Fin 3)).trans (by decide)
  have hbad : Nat.gcd 3 3 ≠ 1 := by decide
  apply hbad
  simpa only [hnext, hmiddle, hlast] using (hcoprime (1 : Fin 3)).1
