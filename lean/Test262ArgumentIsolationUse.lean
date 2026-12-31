import Test262ArgumentIsolationExit

/-! Every draw of Math.random selects one of two syntactic keys. Both convert to the same property key, including a possible zero draw. No assumption about a distribution or about independence is needed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

inductive Reference where
  | name (x : String)
  | first (random : Bool)
  deriving Lean.ToExpr

def deref (m : Frame) : Reference → Option V
  | .name x => DescriptorScripts.lookup m.heap x
  | .first _ => do
    guard (decide (DescriptorScripts.lookup m.heap "arguments" = some (.object m.id)))
    element m (Assign.indexKey 0)

inductive ResultOf (m : Frame) : Reference → V → Prop
  | binding {x v} : DescriptorScripts.lookup m.heap x = some v → ResultOf m (.name x) v
  | subscript {random v} :
      DescriptorScripts.lookup m.heap "arguments" = some (.object m.id) →
      (∀ draw, (if random then randomKey m draw else DescriptorScripts.propertyKey m.heap (num 0)) =
        some (Assign.indexKey 0)) →
      Get FunctionSurface.call (project m) m.id (Assign.indexKey 0) (.object m.id) 4 (.normal v,project m) →
      ResultOf m (.first random) v

theorem resolved {m r v} (ok : deref m r = some v) : ResultOf m r v := by
  cases r with
  | name => exact .binding ok
  | first random =>
    rw [deref] at ok
    obtain ⟨_,bound,read⟩ := unpack ok
    refine .subscript (of_decide_eq_true (ScopeEval.allowed bound)) (fun draw => ?_) (reads read)
    cases random with
    | false => exact both_branches m false
    | true => exact both_branches m draw

end JsProof.Test262.ArgumentIsolation
