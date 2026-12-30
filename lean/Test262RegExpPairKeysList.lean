import Test262RegExpPairKeysChecks

/-! A group of assertions on one live index array preserves the heap
including any dense pairs allocated by earlier assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)


def inspectAll (base : Base) : List Expect → World → Option World
  | [],h => some h
  | q::qs,h => do inspectAll base qs (← inspect base h q)

inductive InspectedAll (base : Base) : List Expect → World → World → Prop where
  | nil : InspectedAll base [] h h
  | cons : Inspected base h q u → InspectedAll base qs u t → InspectedAll base (q::qs) h t

theorem seen (ok : inspectAll base qs h = some t) : InspectedAll base qs h t := by
  induction qs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    rw [inspectAll] at ok
    obtain ⟨u,hit,done⟩ := Assign.bind_some_iff.mp ok
    exact .cons (inspected hit) (ih done)

structure Request where
  expr : RegExpMeasured.Expr
  checks : List Expect
  deriving Lean.ToExpr

structure Single where
  expr : RegExpMeasured.Expr
  expected : Expect
  deriving Lean.ToExpr

def inlineCalls : List Single → World → Option World
  | [],h => some h
  | r::rs,h => do inlineCalls rs (← inspect (.call r.expr) h r.expected)

inductive Calls : List Single → World → World → Prop where
  | nil : Calls [] h h
  | cons : Inspected (.call r.expr) h r.expected u → Calls rs u t → Calls (r::rs) h t

theorem called (ok : inlineCalls rs h = some t) : Calls rs h t := by
  induction rs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    rw [inlineCalls] at ok
    obtain ⟨u,hit,done⟩ := Assign.bind_some_iff.mp ok
    exact .cons (inspected hit) (ih done)

end JsProof.Test262.RegExpPairKeys
