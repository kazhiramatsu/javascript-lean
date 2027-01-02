import JSourceInheritedRenaming

/-! Derive the Test262 Get observation for every property name. The
      model search has room for the wrapper and its two prototypes. -/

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

def Inherited.testDescriptor (setup : Setup) (k : Objects.Key) :=
  (StringIndex.own setup.text (StringGet.table setup) k).orElse
    fun _ => Inherited.smaller k

theorem Inherited.search (made : StringExotic.Created setup.text) (k : Objects.Key) :
    ∃ hit, Objects.Search setup.after freshId k 3 hit ∧
      hit.map Objects.Found.descriptor = Inherited.testDescriptor setup k := by
  have here := StringGet.location made
  have first := StringGet.parent_kept setup (by decide : Family.string.proto ≠ freshId)
    (BoxedBrand.home .string)
  have last := StringGet.parent_kept setup (by decide : 0 ≠ freshId)
    (by rfl : BoxedBrand.initial.node 0 = some Inherited.objectHome)
  rw [Inherited.testDescriptor]
  cases own : StringIndex.own setup.text (StringGet.table setup) k with
  | some d => exact ⟨_,.own here ((StringGet.modern made _).trans own),rfl⟩
  | none =>
    have miss := (StringGet.modern made _).trans own
    change ∃ hit, Objects.Search setup.after freshId k 3 hit ∧
      hit.map Objects.Found.descriptor = Inherited.smaller k
    rw [Inherited.smaller]
    cases head : Inherited.stringHome.own k with
    | some d =>
      exact ⟨_,.parent here miss (StringGet.root setup) (.own first head),rfl⟩
    | none =>
      cases tail : Inherited.objectHome.own k with
      | some d =>
        exact ⟨_,.parent here miss (StringGet.root setup)
          (.parent first head rfl (.own last tail)),rfl⟩
      | none =>
        exact ⟨_,.parent here miss (StringGet.root setup)
          (.parent first head rfl (.missing last tail rfl)),rfl⟩

theorem Inherited.read_eq (made : StringExotic.Created setup.text) (k : Objects.Key) :
    StringExotic.read setup.after k = StringGet.pick (Inherited.testDescriptor setup k) := by
  obtain ⟨hit,walk,result⟩ := Inherited.search made k
  rw [StringExotic.read,walk.run,← result]
  cases hit with
  | none => rfl
  | some found => cases found with | mk _ desc => cases desc <;> rfl

theorem Inherited.test_total (made : StringExotic.Created setup.text) (word : Text) :
    ∃ v, StringExotic.read setup.after (.string word) = some v := by
  rw [Inherited.read_eq made,Inherited.testDescriptor]
  cases own : StringIndex.own setup.text (StringGet.table setup) (.string word) with
  | some desc =>
    obtain ⟨x,got⟩ := (StringGet.table_safe setup).primitive made.size word
    rw [own] at got
    exact ⟨_,StringGet.pick_iff.mpr got⟩
  | none =>
    change ∃ v, StringGet.pick (Inherited.smaller (.string word)) = some v
    by_cases listed : Objects.Key.string word ∈ Inherited.omitted
    · have clean : Inherited.omitted.all (fun k => (Inherited.smaller k).isNone) = true :=
        by decide +kernel
      have absent := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp clean _ listed)
      rw [absent]
      exact ⟨_,rfl⟩
    obtain ⟨v,value⟩ := Inherited.from_parent word
    have same := (Inherited.home_iff _).mpr listed
    rw [show Inherited.older (.string word) = Inherited.builtin word from rfl,
        StringGet.pick_iff.mpr value] at same
    cases h : StringGet.pick (Inherited.smaller (.string word)) with
    | none => rw [h] at same;cases same
    | some => exact ⟨_,rfl⟩

theorem Inherited.get_iff (made : StringExotic.Created setup.text)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value)
    {outcome : Objects.Outcome BoxedBrand.State Objects.Value} :
    Get call setup.after freshId (.string word) receiver 3 outcome ↔
      ∃ v, StringExotic.read setup.after (.string word) = some v ∧
        outcome = (.normal v,setup.after) := by
  constructor
  · intro run
    obtain ⟨v,eq⟩ := Inherited.test_total made word
    exact ⟨v,eq,run.deterministic (StringExotic.reads eq call receiver)⟩
  rintro ⟨v,eq,rfl⟩
  exact StringExotic.reads eq call receiver

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.search
#print axioms JsProof.JSCert.Source.Inherited.read_eq
#print axioms JsProof.JSCert.Source.Inherited.test_total
#print axioms JsProof.JSCert.Source.Inherited.get_iff
