import FlowTypedSequenceDrive
import ObjectTypedInputRun

/-! The object-input overload has the same reads, iterator protocol
and writes as a static call. It reserves its own data block instead of
invoking a user-supplied result constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedSequence
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Static (Context Frame End Phase Ops Operation Action)
open Objects.TypedArrays
open Objects.Assignment.Closing (Hooks)
open Objects.Iteration (Record Move)
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {hooks : Hooks S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}
variable {input : ObjectInput.Ops S} {kind : Element} {port : Port S}
  {a : ObjectInput.Request} {r : Static.Route}
open Objects.ConstructorRealm (instanceObject Realm)

def reserve (input : ObjectInput.Ops S) (kind : Element) (i : ObjectId) (r : Static.Route) :
    Code (Heap S) Frame :=
  Linear.require (r.size ≤ Objects.ArraySearch.limit) <|
    .read fun h =>
      fetch (input.attach h.extra (ObjectInput.record kind i r.size h)) fun state =>
      .write (ObjectInput.allocated h state) (.done (.poll i 0 r))

theorem reserve_effect (input : ObjectInput.Ops S) (kind : Element) (i : ObjectId)
    (r : Static.Route) (h : Heap S) :
    effect (reserve input kind i r) h = ObjectInput.build input kind i h r := by
  rw [reserve,Linear.require,ObjectInput.build]
  by_cases size : r.size ≤ Objects.ArraySearch.limit
  · rw [ite_eq_left size,effect,Linear.lookup]
    rw [show (guard (r.size ≤ Objects.ArraySearch.limit) : Option Unit) = some () by
      rw [guard,ite_eq_left size];rfl]
    cases input.attach h.extra (ObjectInput.record kind i r.size h) <;> rfl
  · rw [ite_eq_right size]
    rw [show (guard (r.size ≤ Objects.ArraySearch.limit) : Option Unit) = none by
      rw [guard,ite_eq_right size];rfl]
    rfl

theorem reserve_iff :
    Runs machine (reserve input kind i r) h q t ↔ ObjectInput.Built input kind i h r t q := by
  rw [Linear.runs_iff,reserve_effect,ObjectInput.build_iff]

def inputFrame (port : Port S) (input : ObjectInput.Ops S) (kind : Element) (i : ObjectId) :
    Step S
  | .build r => reserve input kind i r
  | .start | .validate .. => .blocked "outside the typed object overload"
  | current => tick port ObjectInput.context (ObjectInput.shared input) current

theorem input_effect (ok : Models port (ObjectInput.shared input)) (kind : Element)
    (i : ObjectId) (p : Frame) (h : Heap S) :
    effect (inputFrame port input kind i p) h = ObjectInput.tick input kind i h p := by
  cases p with
  | build => exact reserve_effect ..
  | start | validate => rfl
  | _ => exact tick_effect ok ObjectInput.context _ h

theorem exact_input (ok : Models port (ObjectInput.shared input)) (kind : Element)
    (i : ObjectId) : Implements (inputFrame port input kind i)
      (ObjectInput.tick input kind i) (ObjectInput.run input kind i) :=
  ⟨input_effect ok kind i,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem input_iff (ok : Models port (ObjectInput.shared input)) :
    Execution (inputFrame port input kind i) h p out ↔ ObjectInput.Runs input kind i h p out := by
  rw [execution_iff (exact_input ok kind i)]
  constructor
  · exact fun ⟨_,bounded⟩ => ObjectInput.sound bounded
  · intro steps
    obtain ⟨n,all⟩ := steps.complete
    exact ⟨n,all n (Nat.le_refl _)⟩

end JsProof.Flow.TypedSequence
