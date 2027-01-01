import JSourceReadFrame

/-! Recover every primitive comparison and every descriptor probe
    from the existing Test262 observation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {q : Subscript} {u : Nat}

theorem StringGet.resolved (answer : StringExotic.Resolves q word) : Text.Valid word := by
  obtain ⟨_,_,_,conversion,_⟩ := answer
  exact (Objects.Strings.rendered conversion).1

theorem StringGet.probed (made : StringExotic.Created str) :
    StringExotic.Probed str word u ↔
    StringIndex.property str (.string word) = some (StringIndex.data u) := by
  refine ⟨fun seen => ?_,StringExotic.probe made⟩
  obtain ⟨i,inside,key,_⟩ := seen.inRange
  have found := seen.found
  rw [made.exotic,StringIndex.own,key,StringIndex.base_separate made.size _ i inside] at found
  rw [key]
  exact found

theorem StringGet.unedited (made : StringExotic.Created p.text) (stored : p.Stored) :
    p.after = StringExotic.heap p.text ↔ p.write = none := by
  refine ⟨fun same => ?_,fun eq => by rw [Setup.after,eq]⟩
  rw [Setup.Stored] at stored
  cases w : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨k,v⟩ := pair
    rw [w] at stored
    obtain ⟨_,fresh,success,obj,lookup,hit⟩ := stored
    have miss := (StringGet.absence made fresh success).1
    rw [same,made.lookup] at lookup
    cases lookup
    rw [miss] at hit
    cases hit

theorem StringGet.observed_iff (made : StringExotic.Created p.text) (stored : p.Stored) :
    a.check p = true ↔ a.Observed p := by
  refine ⟨StringExotic.observed made _,fun seen => ?_⟩
  cases a with
  | same q value =>
    obtain ⟨k,resolves,reads⟩ := seen
    rw [Assertion.check,StringReplay.key_iff.mpr resolves]
    exact decide_eq_true ((StringGet.get_iff made (fun _ => resolves.1) _ _).mp
      (reads (fun _ _ _ world => (.normal .undef,world))))
  | verify name w e c =>
    obtain ⟨obj,initial,rfl,rfl,rfl,u,seen⟩ := seen
    have plain := (StringGet.unedited made stored).mp initial
    rw [Assertion.check,obj,plain,StringExotic.probeUnit,(StringGet.probed made).mp seen]
    rfl

theorem StringGet.verified_iff :
    StringExotic.check helpers program = true ↔ StringExotic.Verified helpers program := by
  refine ⟨StringExotic.verified,fun ok => ?_⟩
  have ready := StringGet.ready_iff.mpr ⟨ok.createdObject,ok.initialized⟩
  rw [StringExotic.check,ok.includeMatched,ok.present,ready]
  have visits := ok.tested
  suffices ∀ tests, BigIntMethod.Visits (Assertion.Observed program.setup) tests →
      tests.all (Assertion.check program.setup) = true by
    simp [this _ visits]
  intro tests runs
  induction runs with
  | nil => rfl
  | cons head _ tail =>
    exact (Bool.and_eq_true ..).mpr ⟨(StringGet.observed_iff ok.createdObject ok.initialized).mpr head,tail⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.resolved
#print axioms JsProof.JSCert.Source.StringGet.probed
#print axioms JsProof.JSCert.Source.StringGet.unedited
#print axioms JsProof.JSCert.Source.StringGet.observed_iff
#print axioms JsProof.JSCert.Source.StringGet.verified_iff
