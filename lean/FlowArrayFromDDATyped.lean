import FlowArrayFromDDASetup
import FlowTypedSequenceDrive

/-! Give the constructor an arbitrary implementation. Once the iterator
method returns null, the result and heap are independent of all remaining
operations, including construction and element validation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFromComposition
open Flow (Runs)
open Flow.Linear (machine Code effect isolate insist fetch)
open Objects (ObjectId)
open Objects.TypedArrays (Element)
open Objects.Iteration
open HTMLDDAGetMethod (World Trace hostId tag getter initial)
open HTMLDDAIterator (ops call iteratorKey after)
open HTMLDDAFrom
open GeneratorMeta (key)
open TypedArrayFamily (Family Factory Features)

open Objects.TypedArrays
open Flow.TypedSequence (tick standard drive bounded_iff standard_models exact_static)

def typedContext (ctor : ObjectId) : Static.Context :=
  ⟨.object ctor,.from (.object src) .undef .undef Symbols.Constant.iterator.id⟩

def sources (ctor : ObjectId) (rest : Static.Ops Trace) : Static.Ops Trace :=
  {rest with hooks := ops, constructor := fun _ i => decide (i = ctor)}

def typed (ctor : ObjectId) (rest : Static.Ops Trace) :=
  let actual := sources ctor rest
  drive (tick (standard actual) (typedContext ctor) actual) 4 .start

variable {ctor : ObjectId} {rest : Static.Ops Trace} {log : Trace} {t : World}

theorem typed_iff {whereAt : Static.Phase} {status : Objects.Completion Objects.Value} :
    Runs machine (typed ctor rest) (withLog log) (whereAt,status) t ↔
      whereAt = .openIt ∧ status = .typeError ∧ t = withLog (log ++ [event]) := by
  have bounded : Runs machine (typed ctor rest) (withLog log) (whereAt,status) t ↔
      Static.run (typedContext ctor) (sources ctor rest) 4 (withLog log) .start =
        some ⟨whereAt,status,t⟩ := by
    rw [← Flow.VM.execution_iff]
    exact bounded_iff (out := ⟨whereAt,status,t⟩)
      (exact_static (standard_models (sources ctor rest)) (typedContext ctor))
  have run : Static.run (typedContext ctor) (sources ctor rest) 4 (withLog log) .start =
      some ⟨.openIt,.typeError,withLog (log ++ [event])⟩ := by
    have constructor : Static.constructor (sources ctor rest) (withLog log) (typedContext ctor).ctor = true :=
      decide_eq_true rfl
    rw [Static.run,Static.tick,Static.action,constructor]
    rfl
  rw [bounded,run]
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem typed_failed_iff :
    Runs machine (typed ctor rest) (withLog log) (.openIt,.typeError) t ↔
      Failed (withLog log) .typed t := by
  rw [typed_iff,and_iff_right rfl,and_iff_right rfl]
  constructor
  · rintro rfl; exact typed_error _
  · rintro ⟨_,_,_,run⟩
    have known : HTMLDDAFrom.run .typed (withLog log) =
        some (.typeError,withLog (log ++ [event])) := rfl
    rw [known] at run
    cases run
    rfl

end JsProof.Test262.HTMLDDAFromComposition
