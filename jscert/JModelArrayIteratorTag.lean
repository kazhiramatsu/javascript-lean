import JModelArrayIteratorObserve
import JModelPipeline

/-!
Both assertions consume their own parsed expected string. The inherited
read in the rendering path retains the generator as receiver, in contrast
to the read on the parent itself. Derive the check back from determinism.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIteratorVM
open Objects Test262
open Test262.ArrayIteratorTag (c heap owner instanceId value operations)
open Test262.StringScripts (getter proto World)
open ArrayLengthVM (Read read_iff unique Run)
variable {p : ArrayIteratorTag.Program}

def Tag : ArrayIteratorTag.Program → Prop
  | .tag x => Observe true (.normal (.primitive (.text x)),heap)
  | .rendered x => Observe false (.normal (.primitive (.text x)),heap)

theorem check_iff : Tag p ↔ ArrayIteratorTag.check p = true := by
  cases p with
  | tag x =>
    rw [Tag,observe_iff,ArrayIteratorTag.check,decide_eq_true_eq]
    constructor
    · intro eq
      exact Values.Datum.text.inj (Objects.Value.primitive.inj
        (Objects.Completion.normal.inj (Prod.mk.inj eq).1))
    · rintro rfl; rfl
  | rendered x =>
    rw [Tag,observe_iff,ArrayIteratorTag.check,decide_eq_true_eq]
    exact ⟨fun eq => Objects.Completion.normal.inj (Prod.mk.inj eq).1,
      fun eq => congrArg (fun v => (Objects.Completion.normal v,heap)) eq⟩

theorem tag_iff : Tag p ↔ ArrayIteratorTag.Verified p := by
  refine ⟨fun checked => ArrayIteratorTag.verified (check_iff.mp checked),?_⟩
  intro proof
  cases proof with
  | direct _ _ got =>
    exact observe_iff.mpr (got.deterministic ArrayIteratorTag.direct.2)
  | rendered _ _ _ _ code =>
    exact observe_iff.mpr (unique (render_iff.mpr code)
      (render_iff.mpr ArrayIteratorTag.borrowed.2.2.2))

theorem receivers (ok : Tag p) :
    Entry c instanceId heap ∧ instanceId ≠ owner ∧
    heap.node instanceId = some (proto owner) ∧
    Run (Flow.PrototypeGraph.objectGet StringCreation.boxes (.object instanceId)) heap
      (.normal (.object owner),heap) ∧
    Read getter heap owner Tagging.tagKey (.object owner) 1 (.normal value,heap) ∧
    Read getter heap instanceId Tagging.tagKey (.object instanceId) 3 (.normal value,heap) ∧
    Arrays.classify operations.brands heap (.object instanceId) heap.nodes.length =
      some (.normal false) := by
  have made : Entry c instanceId heap := by
    cases p with
    | tag =>
      obtain ⟨a,t,e,_⟩ := split (direct := true) ok
      obtain ⟨_,rfl,rfl⟩ := entry_iff.mp e
      exact e
    | rendered =>
      obtain ⟨a,t,e,_⟩ := split (direct := false) ok
      obtain ⟨_,rfl,rfl⟩ := entry_iff.mp e
      exact e
  obtain ⟨_,_,_,_,_,node,ne,_⟩ := phases made
  refine ⟨made,ne,node,?_,read_iff.mpr ArrayIteratorTag.direct.2,
    read_iff.mpr ArrayIteratorTag.inherited.2,ArrayIteratorTag.borrowed.2.2.1⟩
  rw [ArrayLengthVM.run_iff,Flow.PrototypeGraph.object_effect]
  exact ArrayIteratorTag.direct.1

theorem tag_file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArrayIteratorTag.Pass mode src ↔
      ∃ a b, Accepted sys s (StringRegExpScan.lexCut a b) ArrayIteratorTag.parse mode src Tag := by
  constructor
  · rintro ⟨a,b,ts,q,lexed,parsed,old⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,q,lexed,parsed,tag_iff.mpr old⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,q,lexed,parsed,seen⟩ := accepted_iff.mp ok
    exact ⟨a,b,ts,q,lexed,parsed,tag_iff.mp seen⟩

end JsProof.JSCert.Registered.ArrayIteratorVM
