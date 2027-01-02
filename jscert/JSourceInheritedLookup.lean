import JSourceInheritedRealm

/-! All data properties on the two initial prototypes are accounted for,
      including overlapping method names. A boxed string can mask them. -/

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

def Inherited.lookup (word : Text) (d : Option Descriptor) :=
  d.orElse fun _ => Inherited.builtin word

theorem Inherited.heap_path (heap : StringGet.Heap st l o str)
    (seen : UniqueGet.answerAt o str word = some d) :
    Inherited.Path st word l (Inherited.lookup word d) := by
  have head := Inherited.Layer.indexed heap.layout seen
  rw [heap.safe.parent] at head
  cases d with
  | none => exact .next head (Inherited.builtins heap word)
  | some => exact .hit head

def Inherited.data (i : Nat) (k : Objects.Key) : Bool :=
  (StringGet.pick ((Inherited.table i).own k)).isSome

theorem Inherited.all_data (i : Nat) (here : i = 70 ∨ i = 61) :
    (Inherited.table i).creationOrder.all (Inherited.data i) = true := by
  rcases here with rfl | rfl <;> decide +kernel

theorem Inherited.selected (here : i = 70 ∨ i = 61) (word : Text) :
    ∃ v, UniqueGet.Yields (Inherited.own i word) v := by
  have someValue : (StringGet.pick (Inherited.own i word)).isSome = true := by
    cases hit : Inherited.own i word with
    | none => rfl
    | some d =>
      have mem := ((Inherited.table i).mem_creationOrder (.string word)).mpr
        (by change (Inherited.own i word).isSome = true; rw [hit]; rfl)
      have ok := List.all_eq_true.mp (Inherited.all_data i here) _ mem
      change (StringGet.pick (Inherited.own i word)).isSome = true at ok
      rw [hit] at ok
      exact ok
  obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp someValue
  exact ⟨v,StringGet.pick_iff.mp eq⟩

theorem Inherited.from_parent (word : Text) :
    ∃ v, UniqueGet.Yields (Inherited.builtin word) v := by
  unfold Inherited.builtin
  cases h : Inherited.own 70 word with
  | none => exact Inherited.selected (i:=61) (.inr rfl) word
  | some d =>
    have first := Inherited.selected (i:=70) (.inl rfl) word
    rw [h] at first
    exact first

theorem Inherited.default_value (word : Text)
    (has : ∃ v, UniqueGet.Yields d v) :
    ∃ v, UniqueGet.Yields (Inherited.lookup word d) v := by
  cases d with
  | none => exact Inherited.from_parent word
  | some => exact has

theorem Inherited.select (heap : StringGet.Heap st l o str)
    (seen : UniqueGet.answerAt o str word = some d) :
    ∃ v, UniqueGet.Yields (Inherited.lookup word d) v := by
  apply Inherited.default_value
  apply UniqueGet.scalar heap.layout.bound _ seen
  intro desc own
  obtain ⟨_,_,_,_,rfl⟩ := heap.safe.fields _ _ own
  exact ⟨_,.data⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.heap_path
#print axioms JsProof.JSCert.Source.Inherited.all_data
#print axioms JsProof.JSCert.Source.Inherited.selected
#print axioms JsProof.JSCert.Source.Inherited.from_parent
#print axioms JsProof.JSCert.Source.Inherited.default_value
#print axioms JsProof.JSCert.Source.Inherited.select
