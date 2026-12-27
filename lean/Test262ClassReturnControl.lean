import Test262ClassReturnBase

/-!
Control completions are distinct from constructor results. A catch handles
only thrown values. A normally completing finally retains its prior completion
and keeps its own effects. IteratorClose retains an incoming throw and otherwise
propagates an abrupt return-method result before constructor validation.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

def handle (d : Definition) (out : Outcome) (handler : Option (String × List Op)) :
    Option Outcome :=
  match out.1,handler with
  | .raised _,some (_,ops) => executeAll d (out.2.note .caught) ops
  | _,_ => some out

def combineFinally (prior : Exit) (last : Outcome) : Outcome :=
  match last.1 with
  | .normal => (prior,last.2)
  | _ => last

def finalize (d : Definition) (out : Outcome) (cleanup : Option (List Op)) :
    Option Outcome := do
  let some ops := cleanup | return out
  let last ← executeAll d (out.2.note .finallyBody) ops
  return combineFinally out.1 last

def attempt (d : Definition) (s : State) (a : Attempt) : Option Outcome := do
  let prior ← executeAll d s a.body
  let handled ← handle d prior a.handler
  finalize d handled a.finalizer

-- The parsed methods are ordinary own methods. @@iterator returns the
-- holder. The one call to next returns a fresh result with done false
-- and no value property. The body returns immediately and does not read
-- the loop variable. An arrow on the holder shares the constructor's this.
def close (d : Definition) (s : State) (source : String) (holder : ObjectId)
    (code : Close) : Option Outcome := do
  let next := s.note .close
  match code with
  | .raise name =>
    let some (.error value) := next.variable name | none
    return (.raised (.iterator value),next.note .throwError)
  | .invoke property =>
    let some (.property captured key,id) := next.arrow | none
    guard (source == captured && property == key)
    let obj ← next.env.h.node holder
    let some (.data (.object actual) ..) := obj.own (arrowKey property) | none
    guard (id == actual)
    -- On success the method returns a fresh {done:true}. Its property
    -- values are unobserved. IteratorClose only checks that it is an object.
    superCall d next

def combineClose (prior : Exit) (closing : Outcome) : Outcome :=
  match prior,closing.1 with
  | .raised _,_ => (prior,closing.2)
  | _,.raised _ => closing
  | _,_ => (prior,closing.2)

def forOf (d : Definition) (s : State) (source : String) (value : Term) : Option Outcome := do
  let some (.iterator id code) := s.variable source | none
  let prior ← evalReturn ((s.note .iterator).note .next) value
  let result ← close d prior.2 source id code
  return combineClose prior.1 result

def executeStep (d : Definition) (s : State) : Step → Option Outcome
  | .perform op => execute d s op
  | .attempt code => attempt d s code
  | .forOf _ src value => forOf d s src value

def runBody (d : Definition) (s : State) : List Step → Option Outcome
  | [] => some (.normal,s)
  | op::tail => do
    let out ← executeStep d s op
    Outcome.continue out (fun next => runBody d next tail)

inductive Reaches (d : Definition) : State → List Step → Outcome → Prop where
  | done : Reaches d s [] (.normal,s)
  | next : executeStep d s op = some (.normal,middle) →
      Reaches d middle rest out → Reaches d s (op::rest) out
  | returned : executeStep d s op = some (.returned v,after) →
      Reaches d s (op::rest) (.returned v,after)
  | raised : executeStep d s op = some (.raised why,after) →
      Reaches d s (op::rest) (.raised why,after)

theorem reaches {d s ops out} (ran : runBody d s ops = some out) :
    Reaches d s ops out := by
  induction ops generalizing s with
  | nil => cases ran; exact .done
  | cons op ops ih =>
    rw [runBody] at ran
    obtain ⟨⟨completion,middle⟩,first,tail⟩ := splitBind ran
    cases completion with
    | normal => exact .next first (ih tail)
    | returned => cases tail; exact .returned first
    | raised => cases tail; exact .raised first

theorem returns_bypass_catch (d : Definition) (s : State) (v : JSVal) (handler) :
    handle d (.returned v,s) handler = some (.returned v,s) := by
  cases handler <;> rfl

theorem finally_returns {d prior block next} {s : State}
    (ok : executeAll d (s.note .finallyBody) block = some (.normal,next)) :
    finalize d (prior,s) (some block) = some (prior,next) := by
  change (do
    let last ← executeAll d (s.note .finallyBody) block
    return combineFinally prior last) = _
  rw [ok]
  rfl

theorem close_raised (v : JSVal) (why : Why) (s : State) :
    combineClose (.returned v) (.raised why,s) = (.raised why,s) := rfl

theorem close_prior (why : Why) (completion : Exit) (s : State) :
    combineClose (.raised why) (completion,s) = (.raised why,s) := rfl

theorem close_normal (v : JSVal) (s : State) :
    combineClose (.returned v) (.normal,s) = (.returned v,s) := rfl
end JsProof.Test262.Classes.Derived
