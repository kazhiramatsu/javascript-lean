import Test262RegExpExecOrderHolder

/-! The unreachable callback models a failing harness assertion. It
has no successful derivation, even if the enclosing script has a catch.
Throwing the TypeError instance is projected to its exception class. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

def Body.run (h : World) : Body → Option (Outcome State Objects.Value)
  | .result v => some (.normal (.primitive (.text v)),mark h true)
  | .signal before n => do
    let ok := match before with
      | none => true
      | some b => decide (localVar h "called" = some (boolean b))
    if ok then some (.throwValue (RegExpExecOrder.numeric n),mark h true) else none
  | .numeric n => some (.normal (RegExpExecOrder.numeric n),h)
  | .fail => if typeError.check h then some (.typeError,h) else none
  | .unreachable => none

inductive Responded (h : World) : Body → Outcome State Objects.Value → Prop where
  | result : marked (mark h true) true →
      Responded h (.result v) (.normal (.primitive (.text v)),mark h true)
  | signal : (∀ b, before = some b → marked h b) → marked (mark h true) true →
      Responded h (.signal before n) (.throwValue (RegExpExecOrder.numeric n),mark h true)
  | numeric : Responded h (.numeric n) (.normal (RegExpExecOrder.numeric n),h)
  | fail : typeError.Read h → Responded h .fail (.typeError,h)

theorem responded (ok : Body.run h b = some out) : Responded h b out := by
  cases b with
  | result => cases ok; exact .result (RegExpExecMatrix.set_mark _ _)
  | numeric => cases ok; exact .numeric
  | unreachable => cases ok
  | fail =>
    rw [Body.run] at ok
    split at ok
    · cases ok; exact .fail (Lookup.read (by assumption))
    · cases ok
  | signal before n =>
    cases before with
    | none =>
      cases ok
      exact .signal (by intros b eq;cases eq) (RegExpExecMatrix.set_mark _ _)
    | some v =>
      change (if decide (localVar h "called" = some (boolean v)) then
        some (.throwValue (RegExpExecOrder.numeric n),mark h true) else none : Option (Outcome State Objects.Value)) = _ at ok
      split at ok
      next yes =>
        cases ok
        exact .signal (by intro _ eq;cases eq;unfold marked;exact of_decide_eq_true yes)
          (RegExpExecMatrix.set_mark _ _)
      next => cases ok

def find (ms : List Method) (v : Objects.Value) := ms.find? fun m => decide (v = .object m.fn)

def invoke (ms : List Method) (h : World) (f recv : Objects.Value) (argv : List Objects.Value) : Option (Outcome State Objects.Value) := do
  let x ← find ms f
  if f = .object x.fn ∧ recv = .object x.owner ∧ argv = [] then x.body.run h else none

def ops (ms : List Method) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with strings.conversion :=
    ⟨StringScripts.lookup,fun _ f => (find ms f).isSome,invoke ms⟩}

theorem invoked (ok : (ops ms).strings.conversion.call h f recv args = some out) :
    ∃ x, find ms f = some x ∧ f = .object x.fn ∧ recv = .object x.owner ∧ args = [] ∧
      Responded h x.body out := by
  change invoke ms h f recv args = _ at ok
  obtain ⟨x,hit,run⟩ := Assign.bind_some_iff.mp ok
  split at run
  next yes => exact ⟨x,hit,yes.1,yes.2.1,yes.2.2,responded run⟩
  next => cases run

end JsProof.Test262.RegExpExecOrder
