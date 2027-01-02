import JSourceInheritedRun

/-! Ruling out accidental value agreement on a missed character. The
      actual prototype tables cannot supply a one-unit string in its place. -/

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

def Inherited.objectValue : Option Objects.Value → Bool
  | some (.object _) => true
  | _ => false

theorem Inherited.objects (here : i = 70 ∨ i = 61) :
    (Inherited.table i).creationOrder.all (fun k =>
      Inherited.objectValue (StringGet.pick ((Inherited.table i).own k))) = true := by
  rcases here with rfl | rfl <;> decide +kernel

theorem Inherited.not_character (here : i = 70 ∨ i = 61) (word : Text) (u : Nat) :
    StringGet.pick (Inherited.own i word) ≠ some (.primitive (.text [u])) := by
  intro eq
  have exists_ : (Inherited.own i word).isSome = true := by
    cases h : Inherited.own i word with
    | some => rfl
    | none => rw [h] at eq; cases eq
  have mem := ((Inherited.table i).mem_creationOrder (.string word)).mpr exists_
  have obj := List.all_eq_true.mp (Inherited.objects here) _ mem
  change Inherited.objectValue (StringGet.pick (Inherited.own i word)) = true at obj
  rw [eq] at obj
  cases obj

theorem Inherited.mismatch (word : Text) (u : Nat) :
    StringGet.pick (Inherited.builtin word) ≠ some (.primitive (.text [u])) := by
  unfold Inherited.builtin
  cases hit : Inherited.own 70 word with
  | none => exact Inherited.not_character (i:=61) (.inr rfl) word u
  | some d =>
    have first := Inherited.not_character (i:=70) (.inl rfl) word u
    rw [hit] at first
    exact first

theorem Inherited.recover (size : str.length ≤ Arrays.maxLength)
    (seen : UniqueGet.answerAt o str word = some d)
    (same : StringGet.pick (Inherited.lookup word d) =
      StringGet.pick (Inherited.descriptor o str word)) :
    d = StringIndex.own str o (.string word) := by
  rw [UniqueGet.answerAt] at seen
  rw [StringIndex.own]
  cases own : o.own (.string word) with
  | some => rw [own] at seen; exact (Option.some.inj seen).symm
  | none =>
    rw [own] at seen
    change IndexReport.answer str word = some d at seen
    rw [IndexReport.answer] at seen
    split at seen
    · cases seen
      cases h : StringIndex.property str (.string word) with
      | none => rfl
      | some desc =>
        obtain ⟨i,lt,_,rfl⟩ := (StringIndex.property_iff size).mp h
        rw [Inherited.descriptor,StringIndex.own,own] at same
        change StringGet.pick (Inherited.builtin word) =
          StringGet.pick (Inherited.lookup word (StringIndex.property str (.string word))) at same
        rw [h] at same
        exact False.elim (Inherited.mismatch word str[i] same)
    split at seen
    · cases seen
    exact (Option.some.inj seen).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.objects
#print axioms JsProof.JSCert.Source.Inherited.not_character
#print axioms JsProof.JSCert.Source.Inherited.mismatch
#print axioms JsProof.JSCert.Source.Inherited.recover
