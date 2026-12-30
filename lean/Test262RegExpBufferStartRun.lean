import Test262RegExpBufferStartRead

/-! A sequence retains the declaration state across line boundaries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (holder index Pristine Frame Created Built recognized recognize)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpTemplate (path text initial site)
open StringFlags (prototype)
open StringMatchIterator (builtinExec)

def execute : Scope → Program → Option Scope
  | state,[] => some state
  | state,b :: bs => do execute (← step state b) bs

inductive Verified : Scope → Program → Scope → Prop where
  | done : Verified x [] x
  | next : Step x b y → Verified y bs z → Verified x (b :: bs) z

theorem verified {state p t} (ok : execute state p = some t) : Verified state p t := by
  induction p generalizing state with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [execute] at ok
    obtain ⟨_,x,y⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped x) (ih y)

theorem Verified.append (first : Verified x p y) (second : Verified y q z) :
    Verified x (p ++ q) z := by
  induction first with
  | done => exact second
  | next head _ ih => exact .next head (ih second)

def check (p : Program) := (execute false p).isSome

end JsProof.Test262.RegExpBufferStart
