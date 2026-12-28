import Test262ResourceEffectCompare

/-! Function declarations were hoisted at Script or callback entry. Each subsequent operation threads the updated store into the next operation. A normal disposal always returns undefined, even when the source ignores it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open Resources (Pending)

def step (s : Frame) : Op → Option Frame
  | .variableDef x d => initializeVar s x d
  | .functionDef .. => some s
  | .errorClass => errorClass s
  | .add x m args => register s x m args
  | .move x => (move s x).map Prod.snd
  | .close x _ => do
    let (.ok .undef,h) ← close s x | none
    return {s with heap := h}
  | .both => do return {s with heap := ← Jobs.together s}
  | .expectError => do return {s with heap := ← expect s}
  | .suppressed a b c => do return {s with heap := ← chain s a b c}
  | .same a b => same s a b
  | .compare d x xs => compare s d x xs

inductive Effect (s : Frame) : Op → Frame → Prop where
  | init : initValue s d = some (v,w) → assign w x v = some u → Effect s (.variableDef x d) u
  | functionDef : Effect s (.functionDef x f) s
  | errorClassDef : errorClass s = some u → Effect s .errorClass u
  | add : Registered s x m args u → Effect s (.add x m args) u
  | moveResult : move s x = some (v,u) → Effect s (.move x) u
  | dispose : Closed s x (.ok .undef,h) → Effect s (.close x asserts) {s with heap := h}
  | both : Jobs.together s = some h → Effect s .both {s with heap := h}
  | reject : expect s = some h → Effect s .expectError {s with heap := h}
  | suppressed : chain s a b c = some h → Effect s (.suppressed a b c) {s with heap := h}
  | sameValue : source s.env s.heap a = some v → source s.env s.heap b = some v →
      Effect s (.same a b) s
  | array : compare s d x xs = some u → Effect s (.compare d x xs) u

theorem effect {s o u} (ok : step s o = some u) : Effect s o u := by
  cases o with
  | variableDef x d =>
    obtain ⟨⟨v,w⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .init first last
  | functionDef => cases ok; exact .functionDef
  | errorClass => exact .errorClassDef ok
  | add => exact .add (registered ok)
  | move x =>
    rw [step] at ok
    cases exec : move s x with
    | none => rw [exec] at ok; cases ok
    | some result =>
      obtain ⟨v,t⟩ := result
      rw [exec] at ok
      cases ok
      exact .moveResult exec
  | close x explicit =>
    obtain ⟨⟨c,h⟩,run,last⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | error => cases last
    | ok v =>
      cases v with
      | primitive a => cases a <;> cases last; exact .dispose (closed run)
      | _ => cases last
  | both =>
    obtain ⟨h,result,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .both result
  | expectError =>
    obtain ⟨h,result,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .reject result
  | suppressed =>
    obtain ⟨h,result,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .suppressed result
  | same =>
    obtain ⟨rfl,v,l,r⟩ := identical ok
    exact .sameValue l r
  | compare => exact .array ok

def run : List Op → Frame → Option Frame
  | [],s => some s
  | o :: rest,s => (step s o).bind (run rest)

inductive Trace : List Op → Frame → Frame → Prop where
  | empty : Trace [] s s
  | next : Effect s o t → Trace rest t u → Trace (o::rest) s u

theorem executed {ops s u} (ok : run ops s = some u) : Trace ops s u := by
  induction ops generalizing s with
  | nil => cases ok; exact .empty
  | cons op ops ih =>
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (effect one) (ih rest)

end JsProof.Test262.ResourceEffect
