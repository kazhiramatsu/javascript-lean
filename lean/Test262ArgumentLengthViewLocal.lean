import Test262ArgumentLengthViewTerms

/-! SameValue checks on exact finite lengths, the copied leading string and every forwarded missing index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def Count.ok (c : Count) :=
  decide (c.size = c.direct ∧ c.size = c.computed)

def Count.Checks (c : Count) (strict : Bool) :=
  Objects.Properties.Applied (actual strict []) lengthKey (descriptor c.size) (changed strict [] c.size) ∧
  getFrom (changed strict [] c.size) lengthKey (num c.direct) ∧
  getFrom (changed strict [] c.size) lengthKey (num c.computed)

theorem local_ok {c : Count} (ok : c.ok = true) (strict) : c.Checks strict := by
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  rw [Count.Checks,← a,← b]
  exact ⟨applied ..,observed ..,observed ..⟩

def Transfer.ok (c : Transfer) :=
  decide (c.extra+1 ≤ Arrays.maxLength ∧ c.stop ≤ c.extra ∧
    c.extra+1 = c.direct ∧ c.extra+1 = c.computed ∧ c.initial = c.first)

def string (v : Text) : V := .primitive (.text v)

def Transfer.Checks (c : Transfer) (strict : Bool) :=
  let x := string c.initial
  let h := entered strict x c.extra
  Objects.Properties.Applied (actual strict [x]) lengthKey (descriptor (c.extra+1))
    (changed strict [x] (c.extra+1)) ∧
  FunctionDispatch.run callable (provide ops (c.extra+1)) (enter strict)
    (outer strict x c.extra) (.primitive .null) arguments (.object 5) = some (.normal .undef,h) ∧
  Get inert h 6 lengthKey (.object 6) 1 (.normal (num c.direct),h) ∧
  Get inert h 6 lengthKey (.object 6) 1 (.normal (num c.computed),h) ∧
  Get inert h 6 (indexKey 0) (.object 6) 1 (.normal (string c.first),h) ∧
  Loop h (c.stop+1) 1

theorem transfer {c : Transfer} (ok : c.ok = true) (strict) : c.Checks strict := by
  obtain ⟨room,enough,a,b,first⟩ := of_decide_eq_true ok
  unfold Transfer.Checks
  dsimp only
  rw [← a,← b,← first]
  exact ⟨applied ..,delivered _ _ _ room,reads_length ..,reads_length ..,
    reads_cell _ _ _ 0 _ room (Nat.succ_pos _) (leading ..),
    loop _ _ _ room 0 c.stop c.stop (Nat.zero_add _) enough⟩

end JsProof.Test262.ArgumentLengthView
