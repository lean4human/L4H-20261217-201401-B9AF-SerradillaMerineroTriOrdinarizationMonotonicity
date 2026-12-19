import MultiplicityTwo

/-- Once the two largest gaps are within the indicated windows, the only
remaining obstruction to filling the third gap comes from the first gap. -/
theorem serradilla_swap_iff_first_gap_difference {S : AddSubmonoid ℕ} {m F1 F2 F3 : ℕ}
    (least : IsLeast {x : ℕ | 0 < x ∧ x ∈ S} m) (large : 2 * m ≤ F3)
    (tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2) :
    (∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) ↔
    F1 < F3 + 2 * m ∧ F2 < F3 + m ∧ (F1 - F3 = m ∨ F1 - F3 ∉ S) := by
  obtain ⟨mPos, mMem⟩ := least.1
  obtain ⟨before2, before1, gap1, gap2, gap3, other⟩ := tops
  have mSmall : m < F3 := by omega
  let A := insert F3 ((S : Set ℕ) \ {m})
  change (∀ a b : ℕ, a ∈ A → b ∈ A → a + b ∈ A) ↔ _
  have description (x : ℕ) : x ∈ A ↔ x = F3 ∨ (x ∈ S ∧ x ≠ m) := by
    simp [A]
  constructor
  · intro closed
    have tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
        ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2 :=
      ⟨before2, before1, gap1, gap2, gap3, other⟩
    refine ⟨serradilla_top_gap_span mPos mMem tops closed,
      serradilla_second_gap_span mPos mMem tops closed, ?_⟩
    by_cases h : F1 - F3 = m
    · exact Or.inl h
    · right
      intro mem
      have sum := closed F3 (F1 - F3) ((description _).mpr (Or.inl rfl))
        ((description _).mpr (Or.inr ⟨mem, h⟩))
      rw [show F3 + (F1 - F3) = F1 by omega] at sum
      rcases (description _).mp sum with equal | ⟨member, _⟩
      · omega
      · exact gap1 member
  · rintro ⟨span1, span2, firstDifference⟩
    have above (x : ℕ) (h : F3 < x) (h1 : x ≠ F1) (h2 : x ≠ F2) : x ∈ A := by
      apply (description _).mpr
      right
      refine ⟨?_, by omega⟩
      by_contra gap
      exact (other x h gap).elim h1 h2
    have addThird (x : ℕ) (member : x ∈ S) (different : x ≠ m) : F3 + x ∈ A := by
      by_cases zero : x = 0
      · simp [zero, description]
      have mLe : m ≤ x := least.2
        (show x ∈ {n : ℕ | 0 < n ∧ n ∈ S} from ⟨by omega, member⟩)
      refine above _ (by omega) ?_ (by omega)
      intro equal
      have difference : F1 - F3 = x := by omega
      rw [difference] at firstDifference
      exact firstDifference.elim different (fun gap => gap member)
    intro a b ha hb
    rcases (description _).mp ha with rfl | ⟨haS, ham⟩
    · rcases (description _).mp hb with rfl | ⟨hbS, hbm⟩
      · exact above _ (by omega) (by omega) (by omega)
      · exact addThird _ hbS hbm
    · rcases (description _).mp hb with rfl | ⟨hbS, hbm⟩
      · simpa only [Nat.add_comm] using addThird _ haS ham
      · apply (description _).mpr
        refine Or.inr ⟨S.add_mem haS hbS, ?_⟩
        intro total
        have positive : 0 < a := by omega
        have mLe := least.2
          (show a ∈ {x : ℕ | 0 < x ∧ x ∈ S} from ⟨positive, haS⟩)
        omega

/-- If the integers immediately above the multiplicity are absent up to
twice the multiplicity, the two span tests are sufficient. -/
theorem serradilla_swap_iff_gap_windows {S : AddSubmonoid ℕ} {m F1 F2 F3 : ℕ}
    (least : IsLeast {x : ℕ | 0 < x ∧ x ∈ S} m) (large : 2 * m ≤ F3)
    (tops : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2)
    (noSmall : ∀ d, m < d → d < 2 * m → d ∉ S) :
    (∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) ↔
    F1 < F3 + 2 * m ∧ F2 < F3 + m := by
  rw [serradilla_swap_iff_first_gap_difference least large tops]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  have positive : 0 < F1 - F3 := by have h12 := tops.1; have h23 := tops.2.1; omega
  rcases lt_trichotomy (F1 - F3) m with below | equal | above
  · right
    intro mem
    exact (Nat.not_le.mpr below) (least.2 ⟨positive, mem⟩)
  · exact Or.inl equal
  · exact Or.inr (noSmall _ above (by omega))

#print axioms serradilla_swap_iff_first_gap_difference
#print axioms serradilla_swap_iff_gap_windows
