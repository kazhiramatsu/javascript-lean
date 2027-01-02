import FlowKeyedEffectsRecord

/-!
Resolve the operation and the two receiver mutation methods before
running any user code. The result records the complete event log, table,
iteration counts and nodes of the getter's post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


def build (x : Exercise) : Query.Op Base :=
  (isolate KeyedCombine.start
    (KeyedTableComposition.constructPlan (.direct .set) (init x))).bind fun
    | (.object i,s) =>
      match s.table i with
      | some ⟨.set,xs⟩ =>
        (KeyedTableComposition.expect s.heap i (key x.op.method.label)
          (.object (KeyedRecord.method x.op))).bind fun _ =>
        (KeyedTableComposition.method s i .set .add).bind fun _ =>
        (KeyedTableComposition.method s i .set .delete).bind fun _ => .done ⟨s,i,xs⟩
      | _ => .blocked "missing Set data"
    | _ => .blocked "Set constructor returned a non-object"

theorem build_eq (x : Exercise) : Query.eval (build x) = KeyedEffects.build x := by
  rw [build,Query.bind,Query.run,KeyedTableComposition.construct_eq,KeyedEffects.build]
  apply continue_eq;rintro ⟨v,s⟩
  cases v with
  | object i =>
    dsimp only
    cases s.table i with
    | none => rfl
    | some item =>
      rcases item with ⟨kind,xs⟩
      cases kind with
      | set =>
        dsimp only
        rw [Query.bind,KeyedTableComposition.expect_eq,KeyedEffects.method]
        apply continue_eq;intro _
        rw [Query.bind,KeyedTableComposition.method_eq]
        apply continue_eq;intro _
        rw [Query.bind,KeyedTableComposition.method_eq];rfl
      | _ => rfl
  | _ => rfl

def drive (fuel : Nat) (arg : Protocol) (x : Exercise) : Query.Op Observation :=
  (build x).bind fun base =>
  (record base.store arg base.receiver base.data).bind fun (r,h) =>
  (isolate h.extra (KeyedSet.loop (actions arg) x.op fuel (.start r.size))).bind
    fun (out,z) => .done ⟨base,out,z,h.nodes⟩

theorem drive_eq (fuel : Nat) (arg : Protocol) (x : Exercise) :
    Query.eval (drive fuel arg x) = (do
      let b ← KeyedEffects.build x
      let (r,h) ← acquire b.store arg b.receiver b.data
      let (out,z) ← Keyed.Combine.run (KeyedEffects.hooks arg) x.op fuel h.extra (.start r.size)
      return ⟨b,out,z,h.nodes⟩) := by
  rw [drive,Query.bind,build_eq]
  apply continue_eq;intro _
  rw [Query.bind,record_eq]
  apply continue_eq;rintro ⟨r,h⟩
  rw [Query.bind,Query.run,KeyedSet.loop_eq (hooks arg)];rfl

theorem fixed_eq (arg : Protocol) (x : Exercise) :
    Query.eval (drive 132 arg x) = KeyedEffects.drive arg x := drive_eq ..

theorem drive_sound (ok : Query.eval (drive fuel arg x) = some obs) : Driven arg x obs := by
  rw [drive_eq] at ok
  obtain ⟨_,made,more⟩ := unpack ok
  obtain ⟨⟨_,_⟩,got,rest⟩ := unpack more
  obtain ⟨⟨_,_⟩,ran,last⟩ := unpack rest
  cases last
  have built := build_iff.mp made
  exact ⟨built,_,_,(acquire_iff built.2.1).mp got,rfl,Keyed.Combine.run_sound ran⟩

theorem drive_complete (ok : Driven arg x obs) :
    Enough fun n => Query.eval (drive n arg x) = some obs := by
  obtain ⟨made,r,h,got,same,body⟩ := ok
  apply (KeyedSet.complete (hooks arg) body).map
  intro f ran
  rw [drive_eq]
  refine repack (build_iff.mpr made) (repack ((acquire_iff made.2.1).mpr got) ?_)
  refine repack ((KeyedSet.loop_iff (hooks arg)).mp ran) ?_
  rw [← same];rfl

theorem driven : (∃ n, Trace (drive n arg x) () obs ()) ↔ Driven arg x obs :=
  ⟨fun ⟨_,run⟩ => drive_sound (Query.trace.mp run),
    fun ok => ((drive_complete ok).map fun _ hit => Query.trace.mpr hit).once⟩

theorem valid (ok : Trace (drive fuel arg x) () obs ()) :
    Keyed.Valid obs.base.store.reg .set obs.final.live ∧ obs.answer.good obs.base.store.reg :=
  (driven.mp ⟨_,ok⟩).valid

end JsProof.Test262.KeyedEffectsComposition
