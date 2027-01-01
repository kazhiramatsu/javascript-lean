import FlowTemporalMatrixRun

/-!
A concrete limit of any uniqueness claim for matrix scripts. The final
exhaustion record fixes the heap but permits another symbol supply.
This is possible even when starting at the reference realm. Each fixed
VM input remains deterministic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

variable {ls : List α} {cell : α → V} {body : α → Plan S} {sym : SymbolId}

def retag (t : World S) (sym : SymbolId) := {t with symbol := sym}

theorem retag_stop (ran : Pass (next r.prior i k none) w a t b) (sym : SymbolId) :
    Pass (next r.prior i k none) w a (retag t sym) b := by
  obtain ⟨last,eq⟩ := stop_iff.mp ran
  exact stop_iff.mpr ⟨⟨last.step,last.done,last.kept⟩,eq⟩

theorem retag_loop (ran : Pass (loop r i cell body ls) w a t b) (sym : SymbolId) :
    Pass (loop r i cell body ls) w a (retag t sym) b := by
  obtain ⟨m,h,openIt,steps⟩ := seq_iff.mp ran
  obtain ⟨u,l,items,last⟩ := seq_iff.mp steps
  exact seq_iff.mpr ⟨m,h,openIt,seq_iff.mpr ⟨u,l,items,retag_stop last sym⟩⟩

theorem retag_execution (ran : Executed strict c p r target w a t b) (sym : SymbolId) :
    Executed strict c p r target w a (retag t sym) b := by
  obtain ⟨e,f,g,m,l,ys,i,u,init,setup,tdz,decl,bound,read,loop,extend⟩ := ran
  refine ⟨e,f,g,m,l,ys,i,u,init,setup,tdz,decl,bound,read,
    (loop_iff outer_iff).mp (retag_loop ((loop_iff outer_iff).mpr loop) sym),extend.kept,?_⟩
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

end JsProof.Test262.TemporalMatrixComposition
