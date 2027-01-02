import JModelIteratorRelayRequest

/-!
Check wrapper branding and invalid-state flags at their actual post-states. For these operations, ordinary property lookup and the data checks coincide.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (ops access)
open IteratorPlan (iterCtor iterProto)
open IteratorApply (Read)
open IteratorFrom (slot)
open Iteration

def Convert (s : IteratorRelay.State) (h : Memory) (w : Handle) (t : Memory) :=
  IteratorApply.Read (ops s).call h iterCtor (key "from") (.object fromId) ∧
  IteratorApply.Read (ops s).call h iterCtor (key "prototype") (.object iterProto) ∧
  w.slot.isSome = true ∧ (data t).invalid = false ∧ Opening s h w t

theorem convert_iff : Convert s h w t ↔ IteratorRelay.Converted s h w t :=
  and_congr IteratorApply.read_iff (and_congr IteratorApply.read_iff
    (and_congr Iff.rfl (and_congr Iff.rfl opening_iff)))

theorem convert_checked : Convert s h w t ↔ IteratorRelay.convert s h = some (w,t) := by
  refine ⟨?_,fun ok => convert_iff.mpr (IteratorRelay.converted ok)⟩
  rintro ⟨first,second,brand,valid,opened⟩
  have call := (ProxyFrom.wrap_iff brand).mpr (opening_iff.mp opened)
  rw [IteratorRelay.convert,property.mp first,property.mp second,call]
  change (guard ((w.slot.isSome && !(data t).invalid) = true) >>= fun _ : Unit =>
      some (w,t)) = _
  rw [brand,valid]
  rfl

def Perform (s : IteratorRelay.State) (w : Handle) (h : Memory) (q : Request) (t : Memory) :=
  IteratorApply.Read (ops s).call h w.id (IteratorFrom.property q) (.object (IteratorFrom.fn q)) ∧
  (data t).invalid = false ∧ ∃ v, Ends (request s w.slot q) h (.normal v) t

theorem perform_iff : Perform s w h q t ↔ IteratorRelay.Performed s h w q t := by
  refine and_congr IteratorApply.read_iff (and_congr Iff.rfl (exists_congr fun v => ?_))
  rw [relation,Flow.Linear.runs_iff,request_eq]

theorem perform_checked : Perform s w h q t ↔ IteratorRelay.perform s h w q = some t := by
  refine ⟨?_,fun ok => perform_iff.mpr (IteratorRelay.performed ok)⟩
  rintro ⟨found,valid,v,ran⟩
  rw [relation,Flow.Linear.runs_iff,request_eq] at ran
  rw [IteratorRelay.perform,property.mp found,slot,ite_eq_left rfl,ran,
    decide_eq_true (show some (Objects.Value.object (IteratorFrom.fn q)) =
      some (Objects.Value.object (IteratorFrom.fn q)) from rfl)]
  change (guard ((!(data t).invalid) = true) >>= fun _ : Unit => some t) = _
  rw [valid]
  rfl

end JsProof.JSCert.Registered.IteratorForwarding
