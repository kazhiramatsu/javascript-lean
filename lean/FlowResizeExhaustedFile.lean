import FlowResizeExhaustedClosed
import FlowResizeLengthCreate
import FlowResizeIterationStart

/-! Run the parsed list twice for the two byte orders, with an
independent fresh buffer and values iterator in each run. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open TypedRABExhausted (Tokens lexAll parse verify)
open ResizeIteration (Begins begins_iff)

structure Completed (p : TypedRABExhausted.Program) (le : Bool) (b : Block) : Prop where
  stored : Stores p le 0 p.contents p.block b
  issued : Begins p.region .int8 b .value
  steps : Executed p le p.commands b TypedRABExhausted.start

theorem completed_iff : Completed p le b ↔ TypedRABExhausted.Completed p le b :=
  ⟨fun h => ⟨stores_iff.mp h.stored,begins_iff.mp h.issued,executed_iff.mp h.steps⟩,
   fun h => ⟨stores_iff.mpr h.stored,begins_iff.mpr h.issued,executed_iff.mpr h.steps⟩⟩

structure Checked (p : TypedRABExhausted.Program) : Prop where
  capacity : p.start ≤ p.maximum
  exact : p.maximum ≤ 4096
  made : ResizeLength.Built p.shape .int8 p.start
  measured : Measured p p.block p.initial
  orders : ∀ le : Bool, ∃ b, Completed p le b

theorem checked_iff : Checked p ↔ TypedRABExhausted.Passed p := by
  constructor
  · intro h
    refine ⟨h.capacity,h.exact,ResizeLength.built_iff.mp h.made,measured_iff.mp h.measured,?_⟩
    intro le
    obtain ⟨b,ok⟩ := h.orders le
    exact ⟨b,completed_iff.mp ok⟩
  · intro h
    refine ⟨h.capacity,h.exact,ResizeLength.built_iff.mpr h.made,measured_iff.mpr h.measured,?_⟩
    intro le
    obtain ⟨b,ok⟩ := h.orders le
    exact ⟨b,completed_iff.mpr ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABExhausted.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABExhausted.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeExhausted
