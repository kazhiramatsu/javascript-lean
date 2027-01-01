import JSourceCopyLines

/-! Order matters, even for repeated inputs. A non-string call has
    no string observation. An empty string has one entry with zero
    unit reads. Preserve successful validation for all other calls. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

variable {tasks priorTasks suffix : List Task} {lines : List Text}

def StringCopy.text (a : Task) : Option Text :=
  match a.source with
  | .primitive (.text s) => some s
  | _ => none

def StringCopy.strings (tasks : List Task) := tasks.filterMap StringCopy.text

inductive StringCopy.Rows (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx) (k : Family) :
    List Task → List Text → Prop where
  | nil : Rows cfg cx k [] []
  | skip {a : Task} {tasks : List Task} {lines : List Text} :
      StringCopy.text a = none → Executes k a a.expected →
      Rows cfg cx k tasks lines → Rows cfg cx k (a::tasks) lines
  | keep {a : Task} {tasks : List Task} {lines : List Text}
      {str seen : Text} {d : StringCopy.Plan} {o : Object} {start : Nat} {z : Memory}
      {xs : ByteConversions.Column} :
      StringCopy.Receipt cfg cx k a str seen d o start z xs →
      Rows cfg cx k tasks lines → Rows cfg cx k (a::tasks) (seen::lines)

theorem StringCopy.text_iff : StringCopy.text a = some str ↔ a.source = .primitive (.text str) := by
  rw [StringCopy.text]
  cases a.source with
  | primitive v => cases v <;> simp
  | symbol | object => simp

theorem StringCopy.Rows.identify (walk : StringCopy.Rows cfg cx k tasks lines) :
    lines = StringCopy.strings tasks := by
  induction walk with
  | nil => rfl
  | skip empty _ _ ih =>
    rw [StringCopy.strings,List.filterMap_cons,empty]; exact ih
  | keep r _ ih =>
    rw [StringCopy.strings,List.filterMap_cons,StringCopy.text_iff.mpr r.begins.source,r.same,ih]
    rfl

theorem StringCopy.rows (cfg : Concrete.Input) (cx : Typed.E .t_execution_ctx)
    (checked : ∀ a ∈ tasks, (a.before.length ≤ 10 ∧ StringCopy.Simple a.offset) ∧
      Executes k a a.expected) : StringCopy.Rows cfg cx k tasks (StringCopy.strings tasks) := by
  induction tasks with
  | nil => exact .nil
  | cons a tasks ih =>
    obtain ⟨cast,ok⟩ := checked a (.head _)
    have rest := ih fun a hit => checked a (.tail _ hit)
    rw [StringCopy.strings,List.filterMap_cons]
    cases value : StringCopy.text a with
    | none => exact .skip value ok rest
    | some str =>
      obtain ⟨_,_,_,_,_,r⟩ := StringCopy.receipt cfg cx (StringCopy.text_iff.mp value) cast ok
      exact .keep r rest

theorem StringCopy.Rows.position
    (walk : StringCopy.Rows cfg cx k (priorTasks ++ a::suffix) lines)
    (src : a.source = .primitive (.text str)) :
    ∃ seen d o start z xs,
      lines[(StringCopy.strings priorTasks).length]? = some seen ∧
      StringCopy.Receipt cfg cx k a str seen d o start z xs := by
  induction priorTasks generalizing lines with
  | nil =>
    cases walk with
    | skip empty => rw [StringCopy.text_iff.mpr src] at empty; cases empty
    | keep r =>
      cases src.symm.trans r.begins.source
      exact ⟨_,_,_,_,_,_,rfl,r⟩
  | cons b bs ih =>
    rw [StringCopy.strings,List.filterMap_cons]
    cases walk with
    | skip empty _ tail =>
      rw [empty]
      exact ih tail
    | keep r tail =>
      rw [StringCopy.text_iff.mpr r.begins.source]
      obtain ⟨_,_,_,_,_,_,loc,unit⟩ := ih tail
      exact ⟨_,_,_,_,_,_,loc,unit⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.text_iff
#print axioms JsProof.JSCert.Source.StringCopy.Rows.identify
#print axioms JsProof.JSCert.Source.StringCopy.rows
#print axioms JsProof.JSCert.Source.StringCopy.Rows.position
