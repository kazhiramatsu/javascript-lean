import Test262ProxyEffectsOperate

/-!
Snapshots from getOwnPropertyDescriptor and getOwnPropertyNames retain their
values. A Test262 truth assertion is an exact comparison with true.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def index : List Text → Nat → V
  | [],_ => .undef
  | s::_,0 => .primitive (.text s)
  | _::ss,n+1 => index ss n

def property : Data → Field → Option V
  | .names xs,.index i => some (index xs i)
  | .names xs,.named "length" => some (num xs.length)
  | .descriptor d,.named "configurable" => some (flag d.configurable)
  | .descriptor d,.named "enumerable" => some (flag d.enumerable)
  | .descriptor d,.named "writable" =>
    match d with
    | .accessor .. => some .undef
    | .data _ w .. => some (flag w)
  | .descriptor d,.named "value" =>
    match d with
    | .accessor .. => some .undef
    | .data v .. => some v
  | _,_ => none

def World.lookup (s : World) (x : String) (f : Field) : Option V := do
  let (y,data) ← s.saved
  guard (x == y)
  property data f

def evaluate (s : World) : Expr → Option Transition
  | .invoke op => invoke s op
  | .tracked => do return (returned (← s.track),s)
  | .member x f => do return (returned (← s.lookup x f),s)
  | .ownTarget k => some (.normal (.own (s.target.own k)),s)

inductive Evaluates (s : World) : Expr → Transition → Prop where
  | invocation : Invokes s op out → Evaluates s (.invoke op) out
  | tracking : s.track = some v → Evaluates s .tracked (returned v,s)
  | lookup : s.lookup x f = some v → Evaluates s (.member x f) (returned v,s)
  | own : Evaluates s (.ownTarget k) (.normal (.own (s.target.own k)),s)

theorem evaluate_iff {s e out} : evaluate s e = some out ↔ Evaluates s e out := by
  constructor
  · intro ok
    cases e with
    | invoke => exact .invocation (invoke_iff.mp ok)
    | tracked =>
      rw [evaluate] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .tracking hit
    | member =>
      rw [evaluate] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .lookup hit
    | ownTarget => cases ok; exact .own
  · intro ran
    cases ran with
    | invocation hit => exact invoke_iff.mpr hit
    | tracking hit | lookup hit => rw [evaluate]; exact repack hit rfl
    | own => rfl

inductive Event where
  | same (v : V)
  | truth
  | typeError
  deriving Repr

def observe : ResultValue → Expect → Option Event
  | .normal (.scalar v),.same x => if v = x then some (.same v) else none
  | .normal (.scalar v),.truth => if v = flag true then some .truth else none
  | .typeError,.typeError => some .typeError
  | _,_ => none

inductive Observed : ResultValue → Expect → Event → Prop where
  | same : Observed (returned v) (.same v) (.same v)
  | truth : Observed (returned (flag true)) .truth .truth
  | typeError : Observed .typeError .typeError .typeError

theorem observe_iff {v test ev} : observe v test = some ev ↔ Observed v test ev := by
  constructor
  · intro ok
    cases v with
    | normal d =>
      cases d with
      | scalar x =>
        cases test with
        | same y =>
          rw [observe] at ok
          by_cases h : x = y
          · subst y; rw [ite_eq_left rfl] at ok; cases ok; exact .same
          · rw [ite_eq_right h] at ok; cases ok
        | truth =>
          by_cases h : x = flag true
          · subst x; cases ok; exact .truth
          · rw [observe,ite_eq_right h] at ok; cases ok
        | typeError => cases ok
      | names | descriptor => cases test <;> cases ok
    | typeError => cases test <;> cases ok; exact .typeError
    | throwValue => cases test <;> cases ok
  · intro observed
    cases observed with
    | same => rw [returned,observe,ite_eq_left rfl]
    | truth | typeError => rfl
end JsProof.Test262.ProxyEffects
