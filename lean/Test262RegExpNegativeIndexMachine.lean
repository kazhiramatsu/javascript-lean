import Test262RegExpNegativeIndexRead
import Test262RegExpInstanceStorage
import Test262RegExpExecArgumentsObserve

/-! At each step the expected values enter only the four observations
after the intrinsic exec call. Each write uses the same receiver as
the ensuing call. Keep the post-call heap for the next iteration. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpNegativeIndex
open Objects
open Values (Text Number)
open Objects.Compound.Power (Engine Inputs ExactAt)
open StringScripts (World State getter)
open RegExpInstanceStorage (Frame Active Created create first store stored)
open RegExpExecArguments (saw Saw)
open PrimitiveHome (key)
open RegExpExec (lastKey)

def number (n : Nat) := Values.Datum.number (Number.ofNat n)
abbrev seen := RegExpExecArguments.read

def observed (q : Expected) (h : World) (r i : ObjectId) : Bool :=
  seen h i (key "index") (number q.index) &&
  seen h i Assign.lengthKey (number q.length) &&
  seen h i (Assign.indexKey 0) (.text q.matched) &&
  seen h r lastKey (number q.cursor)

def Four (q : Expected) (h : World) (r i : ObjectId) :=
  Saw h i (key "index") (number q.index) ∧
  Saw h i Assign.lengthKey (number q.length) ∧
  Saw h i (Assign.indexKey 0) (.text q.matched) ∧
  Saw h r lastKey (number q.cursor)

theorem four (ok : observed q h r i = true) : Four q h r i := by
  obtain ⟨other,cursor⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positions,entry⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨pos,len⟩ := Bool.and_eq_true_iff.mp positions
  exact ⟨saw pos,saw len,saw entry,saw cursor⟩

def trial (p : Program) (a : Active) (h : World) (v : Number) : Option World := do
  if isNegative v then
    let t ← store h a.id (.primitive (.number v))
    let (.normal (some i),u) ← RegExpContext.invoke a.code.rule a.id .exec (.text p.subject) t | none
    if observed p.expected u a.id i then some u else none
  else none

def Trial (p : Program) (a : Active) (h : World) (v : Number) (u : World) :=
  a.code.rule.header.start v = 0 ∧
  ∃ t i, Set getter h a.id lastKey (.primitive (.number v)) (.object a.id) 3 (.normal true,t) ∧
    RegExpContext.Invoked a.code.rule a.id .exec (.text p.subject) t (.normal (some i),u) ∧
    Four p.expected u a.id i

theorem tried (ok : trial p a h v = some u) : Trial p a h v u := by
  unfold trial at ok
  split at ok
  next negative =>
    obtain ⟨t,set,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,q⟩,called,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal raw =>
      cases raw with
      | none => cases done
      | some i =>
        change (if observed p.expected q a.id i then some q else none) = _ at done
        split at done
        next valid =>
          cases done
          exact ⟨starts_zero negative _,t,i,stored set,RegExpContext.invoked called,four valid⟩
        next => cases done
    | _ => cases done
  next => cases ok

end JsProof.Test262.RegExpNegativeIndex
