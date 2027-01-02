import JModelIteratorPropsDiscover
import JModelGeneratorProbe

/-!
Run the descriptor helper in its own world with the same heap nodes. Reinstall the resulting nodes and preserve the iterator slots for any later instruction.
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

open IteratorProps (graph)
open IteratorReceipt (guardStep load require step)
open Flow.Linear (isolate isolate_eq)

def verify (i : ObjectId) (k : Key) (q : Probe) : Code Memory Unit :=
  .read fun h =>
    (isolate (graph h) (GeneratorMetaComposition.probe i k q)).bind fun res =>
      .write {h with nodes := res.2.heap.nodes} (.done ())

theorem verified {i : ObjectId} {k : Key} {q : Probe} {h t : Memory} :
    Ends (verify i k q) h () t ↔
      ∃ d u, GeneratorMeta.Probed (graph h) i k q d u ∧ t = {h with nodes := u.heap.nodes} := by
  rw [verify,relation,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  have ok : (graph h).role i ≠ .names := by
    change GeneratorMeta.intrinsicRole i ≠ .names
    unfold GeneratorMeta.intrinsicRole
    split <;> intro bad <;> cases bad
  constructor
  · rintro ⟨⟨d,u⟩,_,ran,tail⟩
    obtain ⟨probe,rfl⟩ := Flow.Linear.isolate_iff.mp ran
    cases Flow.Runs.write_iff.mp tail
    exact ⟨d,u,(GeneratorProbe.probe_iff ok).mp (relation.mpr probe),rfl⟩
  · rintro ⟨d,u,probed,rfl⟩
    exact ⟨(d,u),h,Flow.Linear.isolate_iff.mpr
      ⟨relation.mp ((GeneratorProbe.probe_iff ok).mpr probed),rfl⟩,.write .done⟩

theorem verify_eq (i : ObjectId) (k : Key) (q : Probe) (h : Memory) :
    result (verify i k q) h = IteratorProps.verify h i k q := by
  rw [verify,load,IteratorReceipt.bind,isolate_eq,GeneratorMetaComposition.probe_eq,
    IteratorProps.verify]
  cases q.run (graph h) i k <;> rfl

def fromFn (q : Probe) : Code Memory Unit :=
  .read fun h =>
    insist (decide (staticRead h iterCtor (key "from") = some (.object IteratorShape.fromId)))
      (verify iterCtor (key "from") q)

theorem from_eq (q : Probe) : result (fromFn q) (realm false) = IteratorProps.fromFn q := by
  rw [fromFn,load,guardStep,IteratorProps.fromFn,verify_eq]

def metadata (draft : Bool) (field : Option Values.Text) (q : Probe) : Code Memory Unit :=
  discover.bind fun _ => method draft iterProto <|
    match field with
    | none => verify iterProto (IteratorProps.methodKey draft) q
    | some name => verify (IteratorProps.method draft) (.string name) q

theorem metadata_eq (draft : Bool) (field : Option Values.Text) (q : Probe) :
    result (metadata draft field q) (realm draft) = IteratorProps.metadata draft field q := by
  rw [metadata.eq_def,step,discovery,IteratorProps.metadata]
  cases IteratorProps.discover draft with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [method_eq]
    cases field <;> rw [verify_eq] <;> rfl

def callable (draft : Bool) (expected : Values.Text) : Code Memory Unit :=
  discover.bind fun _ => method draft iterProto <| .read fun h =>
    fetch (h.node (IteratorProps.method draft)) fun _ =>
      insist (decide (expected = ascii "function")) (.done ())

theorem callable_eq (draft : Bool) (expected : Values.Text) :
    result (callable draft expected) (realm draft) = IteratorProps.callable draft expected := by
  rw [callable,step,discovery,IteratorProps.callable]
  cases IteratorProps.discover draft with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [method_eq,load,IteratorReceipt.pull]
    cases h.node (IteratorProps.method draft) with
    | none => rfl
    | some => rw [require]; rfl

end JsProof.JSCert.Registered.IteratorClients
