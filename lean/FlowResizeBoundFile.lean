import FlowResizeBoundEvents
import FlowTypedGetterView

/-! Direct and inherited width reads agree. Compare every constructor
against the current allocation rather than the maximum reservation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBound
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABBound (Form Exact Attempt backing live projected)
open TypedArrayStates (bufferId targetId)
open TypedCtorBufferComposition (invoke invoke_iff enter enter_iff)
variable {e : Element} {w n i : Nat} {f : Form} {q : Attempt} {p : TypedRABBound.Program}
open TypedRABBound (Safe Tokens lexAll parse verify)
open TypedArrayFamily (Visits visits_iff)
open TypedArrayBrands (number)

structure Run (p : TypedRABBound.Program) (e : Element) : Prop where
  width : TypedGetterComposition.Metadata e "BYTES_PER_ELEMENT" (number e.bytes)
  inherited : ∀ f : Objects.Calls Unit, TypedIntrinsic.Read f (projected e) 1
    (GeneratorMeta.key "BYTES_PER_ELEMENT") 2 (.normal (number e.bytes)) (projected e)
  exactWidth : Trace (natural e.bytes) () () ()
  first : TypedCtorBuffer.start e (backing p.size) false = live p.size
  checks : Batch e p.size (p.calls e.bytes)

theorem run_iff : Run p e ↔ TypedRABBound.Run p e :=
  ⟨fun h => ⟨TypedGetterComposition.width_iff.mp h.width,
    fun f => TypedIntrinsic.trace_iff.mp (h.inherited f),natural_iff.mp h.exactWidth,
    h.first,batch_iff.mp h.checks⟩,
   fun h => ⟨TypedGetterComposition.width_iff.mpr h.width,
    fun f => TypedIntrinsic.trace_iff.mpr (h.derived f),natural_iff.mpr h.exactWidth,
    h.first,batch_iff.mpr h.checks⟩⟩

structure Checked (p : TypedRABBound.Program) : Prop where
  init : Trace (natural p.size) () () ()
  capacity : Trace (natural p.maximum) () () ()
  threshold : Trace (natural p.wider) () () ()
  shape : Safe p
  loops : ∀ enabled, Visits (Run p) (ForOf.Resize.constructors enabled)

theorem passed_iff : Checked p ↔ TypedRABBound.Passed p := by
  constructor
  · intro h
    exact ⟨natural_iff.mp h.init,natural_iff.mp h.capacity,natural_iff.mp h.threshold,
      h.shape,fun enabled => visits_iff.mpr fun e mem =>
        run_iff.mp (visits_iff.mp (h.loops enabled) e mem)⟩
  · intro h
    exact ⟨natural_iff.mpr h.init,natural_iff.mpr h.capacity,natural_iff.mpr h.test,
      h.shape,fun enabled => visits_iff.mpr fun e mem =>
        run_iff.mpr (visits_iff.mp (h.loops enabled) e mem)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABBound.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABBound.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeBound
