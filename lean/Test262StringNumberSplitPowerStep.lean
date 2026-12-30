import Test262StringNumberSplitPowerResult

/-! Materialize the result of the actual conversion trace and compare
it to a separately allocated literal. The same expected list must equal
the fields computed by both executions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open Strings.Protocol (Edition)

def execute (p : Program) (ed : Edition) (i : ObjectId) (h : World) (limit : Number) :
    Option World := do
  let (log,xs) ← split ed i p.digit limit h
  let final ← observe log.heap p xs
  guard (decide (xs = p.expected))
  return final

def Executed (p : Program) (ed : Edition) (i : ObjectId) (h : World) (limit : Number)
    (final : World) :=
  ∃ log, Split ed i p.digit limit h log p.expected ∧ Observed log.heap p p.expected final

theorem executed (ok : execute p ed i h limit = some final) : Executed p ed i h limit final := by
  obtain ⟨⟨log,xs⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,test,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  cases of_decide_eq_true (GeneratorMeta.guarded same)
  exact ⟨log,split_ok call,observed test⟩

end JsProof.Test262.StringNumberSplitPower
