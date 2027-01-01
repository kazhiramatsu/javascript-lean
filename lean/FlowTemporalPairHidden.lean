import FlowTemporalMatrixHidden
import FlowTemporalPairRun

/-!
The final done record in the pair traversal observes the heap,
internal values and calendar entries, and permits a different symbol
supply on the same iteration trace projected to those observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalMatrixComposition (retag retag_loop loop_iff)

theorem retag_execution (ran : Executed strict c p r target w a t b) (sym : SymbolId) :
    Executed strict c p r target w a (retag t sym) b := by
  obtain ⟨e,f,g,m,l,ys,i,u,init,setup,tdz,decl,bound,read,loop,extend⟩ := ran
  refine ⟨e,f,g,m,l,ys,i,u,init,setup,tdz,decl,bound,read,
    (loop_iff iteration_iff).mp (retag_loop ((loop_iff iteration_iff).mpr loop) sym),extend.kept,?_⟩
  intro realm params value id original
  obtain ⟨node,slot,brand,cal⟩ := extend.slots original
  exact ⟨node,slot,brand,cal⟩

theorem variation (ok : p.declarations.all TemporalMatrix.allowed)
    (ran : Pass (run strict c p r target) w a t b) :
    ∃ u, Pass (run strict c p r target) w a u b ∧ u.heap = t.heap ∧
      u.internal = t.internal ∧ u ≠ t := by
  have exec := retag_execution ((execution_iff ok).mp ran) (t.symbol+1)
  exact ⟨_,(execution_iff ok).mpr exec,rfl,rfl,
    fun equal => Nat.succ_ne_self _ (congrArg World.symbol equal)⟩

end JsProof.Test262.TemporalPairComposition
