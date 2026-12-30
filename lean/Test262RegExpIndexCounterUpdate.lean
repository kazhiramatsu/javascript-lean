import Test262RegExpReplaceCounterIncrement

/-! Conversion hooks use a captured writable Number binding. Successful
subtraction is restricted to positive safe integers. Addition uses the
exact shared update fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)
open RegExpReplaceCounter (actions add)
open Update (Direction Operation Executes)
set_option exponentiation.threshold 4096

def subtractOne (x y : Number) : Option Number := do
  let .natural (n+1) := ArraySearch.truncate x | none
  if x = .ofNat (n+1) ∧ y = (Number.ofNat 1).negate ∧ n < ArraySearch.limit then
    some (.ofNat n)
  else none

theorem exact_subtract (ok : subtractOne x y = some z) :
    ∃ n : Nat, x.finiteUnits = some (false,(n+1)*2^1074) ∧ y = (Number.ofNat 1).negate ∧
      z.finiteUnits = some (false,n*2^1074) := by
  unfold subtractOne at ok
  split at ok
  next n _ =>
    split at ok
    next yes =>
      obtain ⟨rfl,rfl,lt⟩ := yes
      cases ok
      have bound : n+1 ≤ 2^53 := Nat.le_trans (show n+1 ≤ ArraySearch.limit from lt) (by decide)
      exact ⟨n,Number.natural_exact bound,rfl,Number.natural_exact (Nat.le_of_succ_le bound)⟩
    next => cases ok
  next => cases ok

structure Body where
  direction : Direction
  result : Datum
  deriving Lean.ToExpr

def Body.operation (b : Body) : Operation := ⟨b.direction,.after⟩

def Body.actionsOn (b : Body) (name : String) :=
  {actions (.variableName name) with sum :=
    match b.direction with | .inc => add | .dec => subtractOne}

def invoke (b : Body) (name : String) (h : World) : Option (Outcome State Objects.Value) := do
  let (.normal _,u) ← Update.run (b.actionsOn name) b.operation h | none
  return (.normal (.primitive b.result),u)

theorem invoked (ok : invoke b name h = some out) :
    ∃ old t, Executes (b.actionsOn name) b.operation h (.normal old,t) ∧
      out = (.normal (.primitive b.result),t) := by
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    cases rest
    exact ⟨_,_,Update.run_iff.mp ran,rfl⟩
  next => cases rest

end JsProof.Test262.RegExpIndexCounter
