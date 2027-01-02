import FlowTypedSequenceTransfer
import FlowTypedPrimitive
import FlowTypedStaticValuesObserve
import Test262TypedStaticAbrupt

/-! The second destination write may throw while converting its object
argument. Only successful conversions enter the indexed store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbruptComposition
open TypedStaticAbrupt
open TypedStaticValues (State Memory)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open TypedSequencePlans (Transfer transferred_iff)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedStaticAbrupt.Program} {e : Element} {z : End State}
  {mapped : Bool} {h t : Memory} {v m : V}
open TypedPrimitiveComposition (raw raw_effect after after_effect after_throw)

def write (p : TypedStaticAbrupt.Program) (id i : Nat) (v : V) :
    Code Memory (Objects.Completion Unit) :=
  after (raw (coercion p) primitiveKey v) fun d =>
    TypedStaticValuesComposition.put p.batch.g.big p.batch.input.size id i (.primitive d)

theorem write_effect (p : TypedStaticAbrupt.Program) (id i : Nat) (v : V) (h : Memory) :
    effect (write p id i v) h = put p h id i v := by
  unfold write put
  exact after_effect (raw_effect _ _ _ _)
    (fun _ _ => TypedStaticValuesComposition.put_effect _ _ _ _ _ _)

theorem raised {exc : V} (id i : Nat)
    (caught : Trace (raw (coercion p) primitiveKey v) h (.throwValue exc) t) :
    Trace (write p id i v) h (.throwValue exc) t :=
  Flow.VM.execution_iff.mpr (after_throw _ (Flow.VM.execution_iff.mp caught))

def port (p : TypedStaticAbrupt.Program) : Flow.TypedSequence.Port State :=
  {TypedStaticValuesComposition.port p.batch with put := write p}

theorem models (p : TypedStaticAbrupt.Program) (e : Element) :
    Flow.TypedSequence.Models (port p) (ops p e) :=
  ⟨TypedStaticValuesComposition.size_effect,TypedStaticValuesComposition.create_effect p.batch,
    write_effect p⟩

def Writes (p : TypedStaticAbrupt.Program) (mapped : Bool) (m : V) (z : End State) (e : Element) :=
  ∀ le, ∃ ys log, Transfer (port p) (p.context mapped) (ops p e) (initial p m)
    (TypedStaticValues.receipt p.batch e) le 3 z ys [] log

theorem writes_iff : Writes p mapped m z e ↔
    Objects.TypedArrays.Static.Runs (p.context mapped) (ops p e) (initial p m) .start z ∧
    ∀ le, ∃ ys log, TypedStaticStore.Committed (TypedStaticValues.receipt p.batch e) le 3
      z.heap.extra.raw ys [] log := by
  constructor
  · intro all
    obtain ⟨_,_,hit⟩ := all false
    refine ⟨((transferred_iff (models p e)).mp hit).1,?_⟩
    intro le
    obtain ⟨ys,log,ran⟩ := all le
    exact ⟨ys,log,((transferred_iff (models p e)).mp ran).2⟩
  · rintro ⟨exec,written⟩ le
    obtain ⟨ys,log,bytes⟩ := written le
    exact ⟨ys,log,(transferred_iff (models p e)).mpr ⟨exec,bytes⟩⟩

end JsProof.Test262.TypedStaticAbruptComposition
