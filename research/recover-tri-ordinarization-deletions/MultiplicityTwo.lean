import Target

/-- The three largest gaps of a semigroup admitting the swap span less than
twice its multiplicity. -/
theorem serradilla_top_gap_span {S : AddSubmonoid ℕ} {m F1 F2 F3 : ℕ}
    (hm : 0 < m) (mem : m ∈ S)
    (tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2)
    (closed : ∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) :
    F1 < F3 + 2 * m := by
  obtain ⟨_, _, gap1, _, _, onlyTop⟩ := tops
  have double : m + m ∈ S := S.add_mem mem mem
  by_contra! far
  have priorGap : F1 - m ∉ S := by
    intro prior
    have sum := S.add_mem prior mem
    exact gap1 ((show F1 - m + m = F1 by omega) ▸ sum)
  have earlierGap : F1 - (m + m) ∉ S := by
    intro earlier
    have sum := S.add_mem earlier double
    exact gap1 ((show F1 - (m + m) + (m + m) = F1 by omega) ▸ sum)
  have near : F1 - (m + m) ≤ F3 := by
    by_contra! h
    have first := onlyTop _ h earlierGap
    have second := onlyTop _ (show F3 < F1 - m by omega) priorGap
    omega
  have doubleSwapped : m + m ∈ insert F3 ((S : Set ℕ) \ {m}) :=
    Set.mem_insert_of_mem _ ⟨double, by simpa using (show m + m ≠ m by omega)⟩
  have sum := closed F3 (m + m) (Set.mem_insert _ _) doubleSwapped
  have equal : F3 + (m + m) = F1 := by omega
  rw [equal] at sum
  exact (Set.mem_insert_iff.mp sum).elim (by omega) (fun h => gap1 h.1)

/-- The second and third largest gaps are separated by less than the
multiplicity whenever the swap is closed. -/
theorem serradilla_second_gap_span {S : AddSubmonoid ℕ} {m F1 F2 F3 : ℕ}
    (hm : 0 < m) (mem : m ∈ S)
    (tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2)
    (closed : ∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) :
    F2 < F3 + m := by
  have span := serradilla_top_gap_span hm mem tops closed
  obtain ⟨_, _, gap1, _, _, onlyTop⟩ := tops
  by_contra! far
  have predecessor : F1 - m ∉ S := by
    intro prior
    exact gap1 ((show F1 - m + m = F1 by omega) ▸ S.add_mem prior mem)
  have first := onlyTop _ (show F3 < F1 - m by omega) predecessor
  omega

theorem serradilla_eligible_excludes_two {g r : ℕ} {S : AddSubmonoid ℕ}
    (eligible : serradillaEligible g r S) : 2 ∉ S := by
  intro hasTwo
  obtain ⟨_, _, m, F1, F2, F3, minimal, _, tops, closed⟩ := eligible
  rcases tops with ⟨ordered32, ordered21, gap1, gap2, gap3, onlyTop⟩
  have mPos := minimal.1.1
  have mSmall := minimal.2 (show 2 ∈ {n : ℕ | 0 < n ∧ n ∈ S} from ⟨by decide, hasTwo⟩)
  have mTwo : m = 2 := by
    by_contra h
    have one : m = 1 := by omega
    have hasOne : 1 ∈ S := one ▸ minimal.1.2
    exact gap1 (by simpa [nsmul_eq_mul] using S.nsmul_mem hasOne F1)
  subst m
  have evenMem (x : ℕ) (hx : Even x) : x ∈ S := by
    obtain ⟨k, rfl⟩ := hx
    have multiple := S.nsmul_mem hasTwo k
    change k * 2 ∈ S at multiple
    rwa [Nat.mul_two] at multiple
  have oddGap (x : ℕ) (hx : x ∉ S) : x % 2 = 1 := by
    by_contra h
    have even : x % 2 = 0 := by omega
    exact hx (evenMem x (Nat.even_iff.mpr even))
  have odd1 := oddGap F1 gap1
  have odd2 := oddGap F2 gap2
  have odd3 := oddGap F3 gap3
  have span := serradilla_top_gap_span (by decide) hasTwo
    ⟨ordered32, ordered21, gap1, gap2, gap3, onlyTop⟩ closed
  omega

/-- At multiplicity three the largest gap repeats one residue class, with its
preceding gap exactly three below it. -/
theorem serradilla_three_top_gap_pattern {S : AddSubmonoid ℕ} {F1 F2 F3 : ℕ}
    (mem : 3 ∈ S)
    (tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2)
    (closed : ∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {3}) →
      b ∈ insert F3 ((S : Set ℕ) \ {3}) → a + b ∈ insert F3 ((S : Set ℕ) \ {3})) :
    F1 = F2 + 3 ∨ F1 = F3 + 3 := by
  have secondSpan := serradilla_second_gap_span (by decide) mem tops closed
  obtain ⟨_, _, gap1, gap2, gap3, onlyTop⟩ := tops
  have residue (n : ℕ) (gap : n ∉ S) : n % 3 ≠ 0 := by
    intro multiple
    have nMem := S.nsmul_mem mem (n / 3)
    change (n / 3) * 3 ∈ S at nMem
    exact gap ((show (n / 3) * 3 = n by omega) ▸ nMem)
  have res1 := residue F1 gap1
  have res2 := residue F2 gap2
  have res3 := residue F3 gap3
  have lower : F3 + 3 ≤ F1 := by omega
  have priorGap : F1 - 3 ∉ S := by
    intro prior
    exact gap1 ((show F1 - 3 + 3 = F1 by omega) ▸ S.add_mem prior mem)
  by_cases eq : F1 = F3 + 3
  · exact Or.inr eq
  · have predecessor := onlyTop _ (show F3 < F1 - 3 by omega) priorGap
    exact Or.inl (by omega)

#print axioms serradilla_top_gap_span
#print axioms serradilla_second_gap_span
#print axioms serradilla_eligible_excludes_two
#print axioms serradilla_three_top_gap_pattern
