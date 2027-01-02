import JModelIteratorPropsCallback

/-!
After finding the correct disposal method, observe its delivered value or its callback effects. A missing observation, abrupt completion or invalid log blocks the enclosing assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorProps (Callback)
open IteratorProps.Disposal (ops methodBody dummy)
open IteratorTrace (setLocal localValue)
open Assignment.Closing (returnKey)
open IteratorProperty (assign assign_eq)
open IteratorReturn (dispose dispose_eq)

open IteratorReceipt (load step require guardStep)
open Flow.Linear (continue_eq)

def observeDispose (hooks : Assignment.Closing.Hooks Cell) (i : ObjectId)
    (k : V → Code Memory Unit) : Code Memory Unit :=
  method true i <| (dispose hooks i).bind fun
    | .normal v => .read fun t => insist (!(data t).invalid) (k v)
    | _ => .blocked "abrupt disposal"

theorem observeDispose_eq (hooks : Assignment.Closing.Hooks Cell) (i : ObjectId)
    (k : V → Code Memory Unit) (h : Memory) :
    result (observeDispose hooks i k) h = (do
      let _ ← IteratorProps.findMethod true h i
      let (.normal v,t) ← Iteration.Dispose.run hooks h i | none
      guard (!(data t).invalid)
      result (k v) t) := by
  rw [observeDispose,method_eq,IteratorReceipt.bind,dispose_eq]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal => exact guardStep _ _ _
  | _ => rfl

def returned (expected : Values.Datum) : Code Memory Unit :=
  discover.bind fun _ =>
    observeDispose dummy iterProto fun v => insist (decide (v = .primitive expected)) (.done ())

theorem returned_eq (expected : Values.Datum) :
    result (returned expected) (realm true) = IteratorProps.Disposal.returned expected := by
  rw [returned,step,discovery,IteratorProps.Disposal.returned]
  apply continue_eq
  intro h
  rw [observeDispose_eq]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal =>
    apply continue_eq
    intro _
    exact require _ _
  | _ => rfl

def calls (c : Callback) : Code Memory Unit :=
  discover.bind fun _ =>
    (setup c).bind fun p =>
      observeDispose (ops p.2 c.done) p.1 fun _ => .read fun h =>
        insist (decide (localValue h "returnCalled" = some (flag c.expectCalled))) <|
          insist (decide (localValue h "argumentCount" = some (.primitive (.number c.expectCount))))
            (.done ())

theorem calls_eq (c : Callback) :
    result (calls c) (realm true) = IteratorProps.Disposal.issued c := by
  rw [calls,step,discovery,IteratorProps.Disposal.issued]
  apply continue_eq
  intro h
  rw [IteratorReceipt.bind,setup_eq]
  cases IteratorProps.Disposal.setup c h with
  | none => rfl
  | some r =>
    obtain ⟨i,fn,t⟩ := r
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [observeDispose_eq]
    apply continue_eq
    intro _
    apply continue_eq
    rintro ⟨exit,z⟩
    cases exit with
    | normal =>
      apply continue_eq
      intro _
      rw [load,guardStep,require]; rfl
    | _ => rfl

end JsProof.JSCert.Registered.IteratorClients
