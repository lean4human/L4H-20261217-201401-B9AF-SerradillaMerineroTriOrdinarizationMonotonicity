import Target

namespace TailGenerator

def Deletable (S : AddSubmonoid ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∈ S ∧ ∀ a b : ℕ, a ∈ S → b ∈ S → a ≠ k → b ≠ k → a + b ≠ k

def remove (S : AddSubmonoid ℕ) (k : ℕ) (hk : Deletable S k) : AddSubmonoid ℕ where
  carrier := {a | a ∈ S ∧ a ≠ k}
  zero_mem' := ⟨S.zero_mem, ne_of_lt hk.1⟩
  add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1, hk.2.2 _ _ ha.1 hb.1 ha.2 hb.2⟩

theorem mem_remove {S : AddSubmonoid ℕ} {k a : ℕ} {hk : Deletable S k} :
    a ∈ remove S k hk ↔ a ∈ S ∧ a ≠ k := Iff.rfl

/-- Deleting a generator below the third largest gap preserves tri-ordinarization
eligibility if the new depth position is absent from the resulting semigroup. -/
theorem eligible_remove {S : AddSubmonoid ℕ} {n r k m F1 F2 F3 : ℕ}
    (hk : Deletable S k) (hnk : n ≤ k) (hkF : k < F3)
    (hcut : n = k ∨ n ∉ S)
    (hgen : (serradillaGaps S).Finite ∧ (serradillaGaps S).ncard = n + 1)
    (hdepth : (serradillaDepthSet S (n + 1)).ncard = r)
    (hm : IsLeast {a : ℕ | 0 < a ∧ a ∈ S} m) (hmn : m ≤ n + 1 - 2)
    (htop : F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
      ∀ a : ℕ, F3 < a → a ∉ S → a = F1 ∨ a = F2)
    (hswap : ∀ a b : ℕ, a ∈ insert F3 ((S : Set ℕ) \ {m}) →
      b ∈ insert F3 ((S : Set ℕ) \ {m}) → a + b ∈ insert F3 ((S : Set ℕ) \ {m})) :
    serradillaEligible (n + 2) r (remove S k hk) := by
  have hmpos : 0 < m := hm.1.1
  have hmk : m ≠ k := by omega
  have hgap : serradillaGaps (remove S k hk) = insert k (serradillaGaps S) := by
    ext a
    change (¬ a ∈ remove S k hk) ↔ a ∈ insert k (serradillaGaps S)
    rw [mem_remove, Set.mem_insert_iff]
    change (¬ (a ∈ S ∧ a ≠ k)) ↔ a = k ∨ a ∉ S
    by_cases ha : a = k <;> simp [ha]
  have hdepthSet : serradillaDepthSet (remove S k hk) (n + 2) =
      serradillaDepthSet S (n + 1) := by
    ext a
    simp only [serradillaDepthSet, Set.mem_ofPred_eq, mem_remove]
    constructor
    · rintro ⟨ha, hal, haS, hak⟩
      have han : a ≠ n := by
        intro han
        subst a
        exact hcut.elim hak (fun h => h haS)
      exact ⟨ha, by omega, haS⟩
    · rintro ⟨ha, hal, haS⟩
      exact ⟨ha, by omega, haS, by omega⟩
  have hnone (a : ℕ) (ha : a ∉ S) : a ∉ remove S k hk :=
    fun ha' => ha (mem_remove.mp ha').1
  refine ⟨⟨hgap ▸ hgen.1.insert k, ?_⟩, hdepthSet ▸ hdepth,
    m, F1, F2, F3, ?_, by omega, ?_, ?_⟩
  · have hkn : k ∉ serradillaGaps S := fun h => h hk.2.1
    rw [hgap, Set.ncard_insert_of_notMem hkn hgen.1, hgen.2]
  · refine ⟨⟨hmpos, mem_remove.mpr ⟨hm.1.2, hmk⟩⟩, ?_⟩
    intro a ha
    exact hm.2 ⟨ha.1, (mem_remove.mp ha.2).1⟩
  · refine ⟨htop.1, htop.2.1, hnone _ htop.2.2.1, hnone _ htop.2.2.2.1,
      hnone _ htop.2.2.2.2.1, ?_⟩
    intro a ha hagap
    apply htop.2.2.2.2.2 a ha
    exact fun h => hagap (mem_remove.mpr ⟨h, by omega⟩)
  · dsimp only
    intro a b ha hb
    have original (x : ℕ) (hx : x ∈ insert F3 ((remove S k hk : Set ℕ) \ {m})) :
        x ∈ insert F3 ((S : Set ℕ) \ {m}) :=
      (Set.mem_insert_iff.mp hx).elim
        (fun h => Set.mem_insert_iff.mpr (Or.inl h))
        (fun h => Set.mem_insert_iff.mpr (Or.inr ⟨(mem_remove.mp h.1).1, h.2⟩))
    have hsum := hswap a b (original a ha) (original b hb)
    rcases Set.mem_insert_iff.mp hsum with heq | hmem
    · exact Set.mem_insert_iff.mpr (Or.inl heq)
    · apply Set.mem_insert_iff.mpr
      apply Or.inr
      refine ⟨mem_remove.mpr ⟨hmem.1, ?_⟩, hmem.2⟩
      intro heq
      have ha' := (Set.mem_insert_iff.mp ha).resolve_left (by omega)
      have hb' := (Set.mem_insert_iff.mp hb).resolve_left (by omega)
      exact hk.2.2 a b (mem_remove.mp ha'.1).1 (mem_remove.mp hb'.1).1
        (mem_remove.mp ha'.1).2 (mem_remove.mp hb'.1).2 heq

theorem recover_remove {S T : AddSubmonoid ℕ} {k : ℕ}
    {hS : Deletable S k} {hT : Deletable T k}
    (heq : remove S k hS = remove T k hT) : S = T := by
  ext a
  by_cases ha : a = k
  · subst a
    exact iff_of_true hS.2.1 hT.2.1
  · have h := SetLike.ext_iff.mp heq a
    simpa [mem_remove, ha] using h

/-- If adding n back violates closure, a tail deletion cannot coincide with a
successor made by deleting n. -/
theorem no_cutoff_collision {S T : AddSubmonoid ℕ} {n k b : ℕ}
    {hS : Deletable S k} {hT : Deletable T n}
    (hb : b ∈ S) (hbk : b ≠ k)
    (hsum : n + b ∉ S) (hsumn : n + b ≠ n) :
    remove S k hS ≠ remove T n hT := by
  intro heq
  have hb' : b ∈ remove T n hT := heq ▸ mem_remove.mpr ⟨hb, hbk⟩
  have hs : n + b ∈ T := T.add_mem hT.2.1 (mem_remove.mp hb').1
  have hs' : n + b ∈ remove T n hT := mem_remove.mpr ⟨hs, hsumn⟩
  rw [← heq] at hs'
  exact hsum (mem_remove.mp hs').1

end TailGenerator
