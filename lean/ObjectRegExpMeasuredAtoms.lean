import ObjectRegExpTrackExec

/-! Offsets in all captures are UTF-16 code-unit positions. A Unicode
atom reads a full code point, while a legacy atom reads a single unit.
Reject candidate starts strictly inside an encoded surrogate pair.
Numbered and named captures share the same span store. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

namespace JsProof.Objects.RegExpMeasured
open Values (Text)
open RegExpIndices (Span)
open RegExpNames (Names)
open RegExpTracks (State Matcher Continuation Reply Forward Hit portion)


def boundary (unicode : Bool) (s : Text) : Nat → Bool
  | 0 => true
  | i+1 =>
    if unicode then
      match s.unitAt i, s.unitAt (i+1) with
      | some u,some v => !decide (Text.SurrogatePair u v)
      | _,_ => true
    else true

theorem paired {s : Text} (a : Text.unitAt s i = some u) (b : s.unitAt (i+1) = some v)
    (yes : Text.SurrogatePair u v) :
    boundary true s (i+1) = false ∧ boundary false s (i+1) = true := by
  rw [boundary,ite_eq_left rfl,a,b]
  change (!decide (Text.SurrogatePair u v)) = false ∧ _
  rw [decide_eq_true yes]
  exact ⟨rfl,rfl⟩

def advance (s : Text) (u : Bool) (c : RegExpUnit.Atom) : Matcher := fun x k =>
  match if u then s.codePointAt x.index else s.unitAt x.index with
  | none => some none
  | some n =>
    if c.accept n then RegExpTracks.advance s (Text.encode n) x k else some none

theorem advance_forward (s : Text) (u : Bool) (c : RegExpUnit.Atom) :
    Forward s (advance s u c) := by
  intro x ok k z hit
  rw [advance] at hit
  split at hit
  · cases hit
  · split at hit
    · exact RegExpTracks.advance_forward x ok k z hit
    · cases hit

def number (s : Text) (i : Nat) : Matcher := fun x k =>
  match x.slot i with
  | none => k x
  | some r => RegExpTracks.advance s (portion s r) x k

theorem number_forward (s : Text) (i : Nat) : Forward s (number s i) := by
  intro x ok k z hit
  rw [number] at hit
  split at hit
  · exact ⟨x,ok,Nat.le_refl _,hit⟩
  · exact RegExpTracks.advance_forward x ok k z hit

/-- A code-unit substring comparison must consume a whole number
of input code points in Unicode mode. In particular a captured lone
lead surrogate cannot consume half of the next scalar. -/
def complete (s : Text) (u : Bool) (m : Matcher) : Matcher := fun x k =>
  m x (fun y => if boundary u s y.index then k y else some none)

theorem complete_hit (f : Forward s m) (ok : x.Valid s)
    (hit : complete s u m x k = some (some z)) :
    ∃ y, y.Valid s ∧ x.index ≤ y.index ∧ boundary u s y.index = true ∧ k y = some (some z) := by
  unfold complete at hit
  obtain ⟨y,valid,le,done⟩ := f x ok _ z hit
  split at done
  next good => exact ⟨y,valid,le,good,done⟩
  next => cases done

theorem complete_forward (f : Forward s m) : Forward s (complete s u m) := by
  intro x ok k z hit
  obtain ⟨y,valid,le,_,done⟩ := complete_hit f ok hit
  exact ⟨y,valid,le,done⟩

def mark (s : Text) (last : Bool) : Matcher := fun x k =>
  if x.index = (if last then s.length else 0) then k x else some none

theorem mark_forward (s : Text) (last : Bool) : Forward s (mark s last) := by
  intro x ok k z hit
  rw [mark] at hit
  split at hit <;> split at hit <;> first | exact ⟨x,ok,Nat.le_refl _,hit⟩ | cases hit

end JsProof.Objects.RegExpMeasured
