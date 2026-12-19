import TailGenerator

namespace TailGenerator

/-- Every earlier gap in the tail has a positive member below the cutoff
that would prevent inserting the gap while retaining additive closure. -/
def EarlierGapsBlocked (S : AddSubmonoid ℕ) (n k : ℕ) : Prop :=
  ∀ j, n ≤ j → j < k → j ∉ S →
    ∃ b, 0 < b ∧ b < n ∧ b ∈ S ∧ j + b ∉ S

theorem no_collision_for_ordered_deletions {S T : AddSubmonoid ℕ} {n k l : ℕ}
    (hk : Deletable S k) (hl : Deletable T l)
    (hnk : n ≤ k) (hkl : k < l) (blocked : EarlierGapsBlocked T n l) :
    remove S k hk ≠ remove T l hl := by
  intro imageEq
  have gapK : k ∉ T := by
    intro member
    have kept : k ∈ remove T l hl := mem_remove.mpr ⟨member, hkl.ne⟩
    rw [← imageEq] at kept
    exact (mem_remove.mp kept).2 rfl
  obtain ⟨b, bPositive, bLow, bMember, gapSum⟩ := blocked k hnk hkl gapK
  have bKept : b ∈ remove T l hl := mem_remove.mpr ⟨bMember, by omega⟩
  rw [← imageEq] at bKept
  have sumKept : k + b ∈ remove S k hk :=
    mem_remove.mpr ⟨S.add_mem hk.2.1 (mem_remove.mp bKept).1, by omega⟩
  rw [imageEq] at sumKept
  exact gapSum (mem_remove.mp sumKept).1

theorem recover_canonical_deletion {S T : AddSubmonoid ℕ} {n k l : ℕ}
    (hk : Deletable S k) (hl : Deletable T l)
    (hnk : n ≤ k) (hnl : n ≤ l)
    (blockS : EarlierGapsBlocked S n k) (blockT : EarlierGapsBlocked T n l)
    (imageEq : remove S k hk = remove T l hl) : k = l ∧ S = T := by
  rcases lt_trichotomy k l with lt | equal | gt
  · exact (no_collision_for_ordered_deletions hk hl hnk lt blockT imageEq).elim
  · subst l
    exact ⟨rfl, recover_remove imageEq⟩
  · exact (no_collision_for_ordered_deletions hl hk hnl gt blockS imageEq.symm).elim

/-- A source carries an admissible deletion position, which may vary between inputs. -/
structure MarkedDeletion (n r : ℕ) where
  semigroup : AddSubmonoid ℕ
  index : ℕ
  deletable : Deletable semigroup index
  atOrAboveCutoff : n ≤ index
  blocked : EarlierGapsBlocked semigroup n index
  eligibleImage : serradillaEligible (n + 2) r (remove semigroup index deletable)

def deletionImage {n r : ℕ} (s : MarkedDeletion n r) :
    { S : AddSubmonoid ℕ // serradillaEligible (n + 2) r S } :=
  ⟨remove s.semigroup s.index s.deletable, s.eligibleImage⟩

theorem deletionImage_injective (n r : ℕ) :
    Function.Injective (deletionImage (n := n) (r := r)) := by
  intro S T h
  obtain ⟨ks, eq⟩ := recover_canonical_deletion S.deletable T.deletable
    S.atOrAboveCutoff T.atOrAboveCutoff S.blocked T.blocked (congrArg Subtype.val h)
  cases S
  cases T
  cases ks
  cases eq
  rfl

def HasSafeDeletion (n r : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  ∃ k, ∃ hk : Deletable S k,
    n ≤ k ∧ EarlierGapsBlocked S n k ∧ serradillaEligible (n + 2) r (remove S k hk)

theorem eligible_deletion_injection (n r : ℕ) :
    ∃ f : { S : AddSubmonoid ℕ // serradillaEligible (n + 1) r S ∧ HasSafeDeletion n r S } →
        { S : AddSubmonoid ℕ // serradillaEligible (n + 2) r S },
      Function.Injective f := by
  classical
  let D := { S : AddSubmonoid ℕ // serradillaEligible (n + 1) r S ∧ HasSafeDeletion n r S }
  have existsMark (s : D) : ∃ mark : MarkedDeletion n r, mark.semigroup = s.val := by
    obtain ⟨k, deletable, cutoff, blocked, eligible⟩ := s.property.2
    exact ⟨⟨s.val, k, deletable, cutoff, blocked, eligible⟩, rfl⟩
  choose mark selected using existsMark
  refine ⟨deletionImage ∘ mark, fun S T eq => ?_⟩
  have sameMark := deletionImage_injective n r eq
  exact Subtype.ext ((selected S).symm.trans ((congrArg MarkedDeletion.semigroup sameMark).trans
    (selected T)))

end TailGenerator

#print axioms TailGenerator.recover_canonical_deletion
#print axioms TailGenerator.deletionImage_injective
#print axioms TailGenerator.eligible_deletion_injection
