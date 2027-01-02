import FlowGlobalVisibilityBinding
import FlowForInWalk

/-!
Assignments and every comparison execute on the live loop heap.
The body reads the current binding again for each comparison.
The closed path is not assigned an arbitrary fuel cap. Every
terminating VM walk agrees on its exact key list and final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

open Flow.ForInLoop (Models Completed completed_iff)

def exclude (call : Hook) (b : Binding) (i : ObjectId) : List Text → Code Store Unit
  | [] => .done ()
  | q::qs =>
    (load call b i).bind fun value =>
      if value = .primitive (.text q) then .blocked "visible intrinsic"
      else exclude call b i qs

theorem exclude_eq (call b i) (tests : List Text)
    (hit : Binding.assign b i k h = some t) :
    store (exclude call b i tests) t =
      if GlobalVisibility.passes k tests then some t else none := by
  have seen := trace_iff.mp (store_and_read call hit).2
  induction tests with
  | nil => rfl
  | cons q qs ih =>
    rw [exclude,store_continue seen,GlobalVisibility.passes]
    by_cases same : k = q
    · subst q
      rw [ite_eq_left rfl,ite_eq_left rfl];rfl
    · have diff : (Objects.Value.primitive (.text k)) ≠ .primitive (.text q) :=
        fun eq => same (Values.Datum.text.inj (Objects.Value.primitive.inj eq))
      rw [ite_eq_right diff,ite_eq_right same]
      exact ih

def visit (call : Hook) (b : Binding) (i : ObjectId) (tests : List Text) (k : Text) :=
  (assign call b i k).bind fun _ => exclude call b i tests

theorem model (call b i tests) : Models (visit call b i tests) (Binding.body b i tests) := by
  intro k h
  rw [visit,store_then,assign_eq,Binding.body]
  cases hit : Binding.assign b i k h with
  | none => rfl
  | some t => exact exclude_eq call b i tests hit

def Visits (call : Hook) (b : Binding) (i : ObjectId) (tests : List Text) (h : Store)
    (ks : List Text) (t : Store) :=
  Completed (visit call b i tests) h (Objects.ForIn.start i) ks t

theorem visits_iff {fuel : Nat}
    (ends : Objects.ForIn.Ends h (Objects.ForIn.start i) fuel)
    (ready : b.Bound i h) (hidden : Hidden h i tests) :
    Visits call b i tests h ks t ↔ Loop b i tests h ks t := by
  rw [Visits,completed_iff (model call b i tests)]
  constructor
  · intro walked
    obtain ⟨_,_,actual⟩ := GlobalVisibility.completed ends ready hidden
    obtain ⟨rfl,rfl⟩ := walked.deterministic actual.1
    exact actual
  · exact And.left

theorem ordinary (call : Hook) (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid (some i)) (ready : b.Bound i h) (hidden : Hidden h i tests) :
    ∃ ks t, Visits call b i tests h ks t ∧ Loop b i tests h ks t := by
  obtain ⟨ks,t,loop⟩ := GlobalVisibility.complete_ordinary linked acyclic valid ready hidden
  exact ⟨ks,t,(completed_iff (model call b i tests)).mpr loop.1,loop⟩

end JsProof.Test262.GlobalVisibilityComposition
