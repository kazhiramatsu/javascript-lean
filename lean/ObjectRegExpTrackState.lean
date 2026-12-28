import ObjectRegExpIndexPairs
import ObjectRegExpReferenceNames

/-! Forward UTF-16 matching with actual capture boundaries. Projection
to the existing capture array model always slices the original subject.
Unmatched captures have no entry. A zero-length match has a real span. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open RegExpIndices (Span)
open Values (Text)

structure State where
  index : Nat
  captures : List (Nat × Span) := []
  deriving Lean.ToExpr, Repr, DecidableEq

def portion (s : Text) (r : Span) : Text := (s.drop r.first).take (r.limit - r.first)

def State.cursor (x : State) (s : Text) : RegExpCore.Cursor :=
  ⟨x.index,s.drop x.index,x.captures.map fun p => (p.1,portion s p.2)⟩

def State.slot (x : State) (i : Nat) : Option Span :=
  (x.captures.find? fun p => p.1 == i).map Prod.snd

theorem text_slot (x : State) (s : Text) (i : Nat) :
    (x.cursor s).slot i = (x.slot i).map (portion s) := by
  unfold RegExpCore.Cursor.slot State.cursor State.slot
  dsimp only
  induction x.captures with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    dsimp only
    split
    · rfl
    · exact ih

def State.store (x : State) (i : Nat) (y : State) : State :=
  {y with captures := (i,⟨x.index,y.index⟩) :: y.captures}

def State.clear (x : State) (n count : Nat) : State :=
  {x with captures := x.captures.filter fun p => !decide (n ≤ p.1 ∧ p.1 < n + count)}

theorem stored (x y : State) (i j : Nat) :
    (x.store i y).slot j = if i = j then some ⟨x.index,y.index⟩ else y.slot j := by
  rw [State.slot,State.store,List.find?_cons]
  dsimp only
  split
  next eq => rw [ite_eq_left (Nat.eq_of_beq_eq_true eq)];rfl
  next ne =>
    rw [ite_eq_right (fun e : i = j => Bool.false_ne_true (ne.symm.trans (e ▸ Nat.beq_refl _)))]
    rfl

theorem cleared (x : State) (n count i : Nat) :
    (x.clear n count).slot i = if n ≤ i ∧ i < n + count then none else x.slot i := by
  unfold State.clear State.slot
  dsimp only
  induction x.captures with
  | nil => split <;> rfl
  | cons p xs ih =>
    rw [List.find?_cons]
    by_cases eq : p.1 = i
    · subst i
      rw [show (p.1 == p.1) = true from Nat.beq_refl _]
      by_cases yes : n ≤ p.1 ∧ p.1 < n + count
      · rw [List.filter_cons,decide_eq_true yes,ite_eq_right (show ¬ (!true) = true from Bool.false_ne_true)]
        rw [ih,ite_eq_left yes,ite_eq_left yes]
      · rw [List.filter_cons,decide_eq_false yes,ite_eq_left (show (!false) = true from rfl)]
        rw [List.find?_cons,show (p.1 == p.1) = true from Nat.beq_refl _,ite_eq_right yes]
    · have diff : (p.1 == i) = false := Bool.eq_false_iff.mpr (fun h => eq (Nat.eq_of_beq_eq_true h))
      rw [diff,List.filter_cons]
      split
      · rw [List.find?_cons,diff];exact ih
      · exact ih

def State.Valid (x : State) (s : Text) :=
  x.index ≤ s.length ∧ ∀ i r, x.slot i = some r → r.first ≤ r.limit ∧ r.limit ≤ x.index

theorem State.Valid.span {x : State} (ok : x.Valid s) (hit : x.slot i = some r) :
    r.Valid s :=
  ⟨(ok.2 i r hit).1,Nat.le_trans (ok.2 i r hit).2 ok.1⟩

theorem State.Valid.store {x y : State} (ok : y.Valid s) (le : x.index ≤ y.index) (i : Nat) :
    (x.store i y).Valid s := by
  refine ⟨ok.1,?_⟩
  intro j r found
  rw [stored] at found
  split at found
  · cases found;exact ⟨le,Nat.le_refl _⟩
  · exact ok.2 j r found

theorem State.Valid.clear {x : State} (ok : x.Valid s) (n count : Nat) :
    (x.clear n count).Valid s := by
  refine ⟨ok.1,?_⟩
  intro i r found
  rw [cleared] at found
  split at found
  · cases found
  · exact ok.2 i r found

theorem State.Valid.advance {x : State} (ok : x.Valid s) (le : x.index ≤ k) (small : k ≤ s.length) :
    ({x with index := k} : State).Valid s := by
  refine ⟨small,?_⟩
  intro i r found
  have seen := ok.2 i r found
  exact ⟨seen.1,Nat.le_trans seen.2 le⟩

end JsProof.Objects.RegExpTracks
