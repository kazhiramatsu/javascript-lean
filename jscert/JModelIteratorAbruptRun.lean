import JModelIteratorAbruptOccurrence

/-!
Connect method validation and next capture to the unique value failure path. The field and constructor reads operate on their respective heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
open IteratorClassFields (FieldRead)
open IteratorProxyValue (context)
open IteratorTrace (required)
open IteratorInputs (operation)

def Run (p : IteratorProxyValue.Program) (i : ObjectId) (h t : Memory) :=
  let call := (ops i p.spec).call
  FieldRead call h i p.test.before ∧
  IteratorApply.Read call h i (key p.test.method.label) (.object p.test.method.id) ∧
  ∃ r u op err,
    Ends (IteratorGate.enter (context i p.spec) .fixed (required p.test.method) p.fn (.object i))
      h (.normal (none,r)) u ∧
    operation (p.seed.map Objects.Value.primitive) p.test.method p.fn = some op ∧
    Failure i p.spec r u (.object err) t ∧
    (data t).invalid = false ∧
    IteratorApply.Read call t err (key "constructor") (.object p.ctor) ∧
    FieldRead call t i p.test.after

theorem run_iff : Run p i h t ↔ IteratorProxyValue.Observed p i h t := by
  constructor
  · rintro ⟨pre,found,r,u,op,err,entered,method,failed,clean,ctor,post⟩
    exact ⟨IteratorClassFields.read_iff.mp pre,IteratorApply.read_iff.mp found,r,u,op,err,
      IteratorGate.enter_iff.mp entered,method,failure_iff.mp failed,stops failed _,clean,
      IteratorApply.read_iff.mp ctor,IteratorClassFields.read_iff.mp post⟩
  · rintro ⟨pre,found,r,u,op,err,entered,method,failed,_,clean,ctor,post⟩
    exact ⟨IteratorClassFields.read_iff.mpr pre,IteratorApply.read_iff.mpr found,r,u,op,err,
      IteratorGate.enter_iff.mpr entered,method,failure_iff.mpr failed,clean,
      IteratorApply.read_iff.mpr ctor,IteratorClassFields.read_iff.mpr post⟩

theorem run_checked : Run p i h t ↔ IteratorProxyValue.run p i h = some t := by
  refine ⟨?_,fun ok => run_iff.mpr (IteratorProxyValue.observed ok)⟩
  rintro ⟨pre,found,r,u,op,err,entered,method,failed,clean,ctor,post⟩
  have before := (IteratorClassFields.inspect_iff (quiet i p.spec)).mpr pre
  have after := (IteratorClassFields.inspect_iff (quiet i p.spec)).mpr post
  have get := (IteratorClassFields.intrinsic (quiet i p.spec)).mpr found
  have error := (IteratorClassFields.static_iff (quiet i p.spec)
    (v := .object p.ctor) (by intro bad; cases bad)).mpr ctor
  rw [relation,Flow.Linear.runs_iff,IteratorGate.enter_eq] at entered
  rw [IteratorProxyValue.run,before,get,entered,method]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [checked.mp failed]
  change (do
    guard (!(data t).invalid)
    guard (decide (staticRead t err (key "constructor") = some (Objects.Value.object p.ctor)))
    guard (IteratorClosure.inspect t i p.test.after)
    return t : Option Memory) = _
  rw [clean,error,after,decide_eq_true (show some (Objects.Value.object p.ctor) =
    some (Objects.Value.object p.ctor) from rfl)]
  rfl

end JsProof.JSCert.Registered.IteratorValueFailure
