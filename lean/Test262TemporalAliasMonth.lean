import ObjectTemporalAliasWindow
import Test262TemporalAliasString

/-!
The year near the 1972 cutoff is a search hint. Neither the hint nor
the computed ISO date is trusted. Reference membership, the inverse
calendar lookup and maximality are all checked before acceptance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)
open Civil (Code)

def top : Alias.Id → Option Int
  | .civil => some 1392
  | .alem => some 7465
  | .iso => none

def attempt (s : Civil.System) (c : Code) (d : Nat) (y : Int) : Option Date := do
  let z ← s.plan y
  let m ← z.ordinal c
  let ref := CalendarYear.dateAt (z.local m d)
  guard (Alias.checked s c d y m ref)
  return ref

def choose (s : Civil.System) (c : Code) (d : Nat) : Nat → Int → Option Date
  | 0,_ => none
  | n+1,y => match attempt s c d y with
    | some ref => some ref
    | none => choose s c d n (y-1)

theorem reference {s : Civil.System} {c : Code} {d n : Nat} {y : Int} {ref : Date}
    (ok : choose s c d n y = some ref) : ∃ z m, Reference s c d z m ref := by
  induction n generalizing y with
  | zero => cases ok
  | succ n ih =>
    rw [choose] at ok
    cases h : attempt s c d y with
    | none => rw [h] at ok; exact ih ok
    | some v =>
      rw [h] at ok
      cases ok
      unfold attempt at h
      obtain ⟨z,_,h⟩ := unpack h
      obtain ⟨m,_,h⟩ := unpack h
      let date := CalendarYear.dateAt (z.local m d)
      change (do guard (Alias.checked s c d y m date); pure date : Option Date) = some ref at h
      cases t : Alias.checked s c d y m date with
      | false => rw [t] at h; cases h
      | true =>
        rw [t] at h
        have key : some date = some ref := h
        exact ⟨y,m,Option.some.inj key ▸ latest t⟩

end JsProof.Test262.TemporalAlias
