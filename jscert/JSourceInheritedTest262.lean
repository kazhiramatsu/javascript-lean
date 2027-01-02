import JSourceInheritedSearch

/-! The exact scope of the Test262 comparison. On any own miss the
      minimal realm differs on four names. An ordinary own hit masks
      that difference. Outcomes include the entire post-state. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup)
open JsProof.Test262.BoxedBrand (Family freshId)
variable {setup : Setup} {k : Objects.Key}

def Inherited.Comparable (setup : Setup) (word : Text) : Prop :=
  StringIndex.own setup.text (StringGet.table setup) (.string word) = none →
    Objects.Key.string word ∉ Inherited.omitted

theorem Inherited.comparable_iff (made : StringExotic.Created setup.text) (word : Text) :
    (StringExotic.read setup.after (.string word)).map Inherited.rename =
      StringGet.pick (Inherited.descriptor (StringGet.table setup) setup.text word) ↔
    Inherited.Comparable setup word := by
  rw [Inherited.read_eq made,Inherited.Comparable,Inherited.testDescriptor,
    Inherited.descriptor,Inherited.lookup]
  cases own : StringIndex.own setup.text (StringGet.table setup) (.string word) with
  | some desc =>
    obtain ⟨_,got⟩ := (StringGet.table_safe setup).primitive made.size word
    rw [own] at got
    cases got
    exact iff_of_true rfl (by intro eq;cases eq)
  | none =>
    exact (Inherited.home_iff (.string word)).trans ⟨fun h _ => h,fun h => h rfl⟩

def Inherited.Paired (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (setup : Setup) (word : Text)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) : Prop :=
  ∃ v, Get call setup.after freshId (.string word) receiver 3 (.normal v,setup.after) ∧
    StringGet.Observes cfg st cx l word (Inherited.rename v)

theorem Inherited.paired_iff (made : StringExotic.Created setup.text)
    (heap : StringGet.Heap st l (StringGet.table setup) setup.text)
    (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    Inherited.Paired cfg st cx l setup word call receiver ↔
      Inherited.Comparable setup word := by
  rw [← Inherited.comparable_iff made]
  constructor
  · rintro ⟨v,test,source⟩
    obtain ⟨z,eq,same⟩ := (Inherited.get_iff made call receiver).mp test
    have r : v = z := Objects.Completion.normal.inj (Prod.mk.inj same).1
    subst z
    rw [eq,Option.map_some]
    exact (StringGet.pick_iff.mpr ((Inherited.observes heap valid).mp source)).symm
  intro same
  obtain ⟨v,got⟩ := Inherited.test_total made word
  rw [got,Option.map_some] at same
  exact ⟨v,StringExotic.reads got call receiver,
    (Inherited.observes heap valid).mpr (StringGet.pick_iff.mp same.symm)⟩

theorem Inherited.fidelity (made : StringExotic.Created setup.text)
    (heap : StringGet.Heap st l (StringGet.table setup) setup.text)
    (valid : Text.Valid word) (same : Inherited.Comparable setup word)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value)
    {outcome : Objects.Outcome BoxedBrand.State Objects.Value} (cfg : Input)
    (cx : E .t_execution_ctx) :
    Get call setup.after freshId (.string word) receiver 3 outcome ↔
      ∃ v, StringGet.Observes cfg st cx l word v ∧
        outcome = (.normal (Inherited.rename v),setup.after) := by
  obtain ⟨z,test,source⟩ := (Inherited.paired_iff made heap valid cfg cx call receiver).mpr same
  constructor
  · intro actual
    exact ⟨_,source,by rw [Inherited.involution];exact actual.deterministic test⟩
  rintro ⟨v,got,rfl⟩
  have a := StringGet.pick_iff.mpr ((Inherited.observes heap valid).mp source)
  have b := StringGet.pick_iff.mpr ((Inherited.observes heap valid).mp got)
  rw [Option.some.inj (b.symm.trans a),Inherited.involution]
  exact test

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.comparable_iff
#print axioms JsProof.JSCert.Source.Inherited.paired_iff
#print axioms JsProof.JSCert.Source.Inherited.fidelity
