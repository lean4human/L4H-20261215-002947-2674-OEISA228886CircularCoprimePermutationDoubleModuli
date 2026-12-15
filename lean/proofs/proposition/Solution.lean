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
  have hmiddleVal : (e (1 : Fin 3)).val = 1 := by
    have hbound : (e (1 : Fin 3)).val < 3 := (e (1 : Fin 3)).isLt
    omega
  have hnext : finRotate 3 (1 : Fin 3) = Fin.last 2 :=
    (finRotate_apply (1 : Fin 3)).trans (by decide)
  have hnextVal : (e (finRotate 3 (1 : Fin 3))).val = 2 := calc
    (e (finRotate 3 (1 : Fin 3))).val = (e (Fin.last 2)).val :=
      congrArg (fun i : Fin 3 => (e i).val) hnext
    _ = (Fin.last 2).val := congrArg Fin.val hlast
    _ = 2 := rfl
  have hsum : (e (1 : Fin 3)).val + (e (finRotate 3 (1 : Fin 3))).val = 3 := by
    rw [hmiddleVal, hnextVal]
  have hmodulus : (2 : ℕ) * 2 - 1 = 3 := rfl
  have hcoprimeAtOne :
      Nat.gcd ((e (1 : Fin 3)).val + (e (finRotate 3 (1 : Fin 3))).val) (2 * 2 - 1) = 1 :=
    (hcoprime (1 : Fin 3)).1
  rw [hsum, hmodulus] at hcoprimeAtOne
  have hbad : Nat.gcd 3 3 ≠ 1 := by decide
  exact hbad hcoprimeAtOne
