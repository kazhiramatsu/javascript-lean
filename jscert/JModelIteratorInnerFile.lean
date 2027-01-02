import JModelIteratorInnerLayer

/-!
Each fallback item uses the previous heap. The exceptional branch requires an actual TypeError during the next request. The success branch captures the delegated iterator and compares the collected values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFlat
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorBox.Driver (Actions core driver byRequest property)
open IteratorStream (Source)
open IteratorPlan (Method staticRead)
open IteratorFrom (initial func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}
open IteratorInner (Mapper KeyName extend mapActions delegated capture)
open ConcatPlan (pack)
open IteratorCollect (compare compare_eq)

open ConcatClient (each each_eq each_append)
open IteratorActions (ask ask_eq)
open IteratorFrom (Fallback)

def final (item : Fallback) (a : Actions) (i : ObjectId) : Code Memory Unit :=
  match item.expected with
  | none =>
    (ask a i .next).bind fun
      | .typeError => .done ()
      | _ => .blocked "expected a TypeError on next"
  | some xs => compare a i (.object i) (xs.map Objects.Value.primitive)

def one (g source : Source) (item : Fallback) : Code Memory Unit :=
  (generated delegated (capture source item.symbol) g).bind fun (a,i) => final item a i

theorem one_eq (g source : Source) (item : Fallback) (h : Memory) :
    store (one g source item) h = IteratorInner.oneFallback g source h item := by
  rw [one,IteratorInner.oneFallback]
  refine (handoff _ _ (generated_eq _ _ _ _) (final item)).trans ?_
  apply continue_eq
  rintro ⟨a,i,t⟩
  dsimp only
  rw [final]
  cases item.expected with
  | some => exact compare_eq _ _ _ _ _
  | none =>
    dsimp only
    rw [store_bind,ask_eq]
    apply continue_eq
    rintro ⟨e,b⟩
    cases e <;> rfl

theorem rejected {g source : Source} {item : Fallback} (absent : item.expected = none)
    (ran : Ends (one g source item) h () u) :
    ∃ a i t, Ends (generated delegated (capture source item.symbol) g) h (a,i) t ∧
      Ends (IteratorFrames.dispatch (core a) i .next) t .typeError u := by
  rw [relation,store_iff,one_eq] at ran
  obtain ⟨a,i,t,began,step⟩ := IteratorInner.fallback_abrupt absent ran
  refine ⟨a,i,t,?_,IteratorFrames.dispatch_iff.mpr step⟩
  rw [relation,Flow.Linear.runs_iff,generated_eq,began]
  rfl

def plan : IteratorInner.Program → Code Memory Unit
  | .repeatValues g array i xs => repeated g array i xs
  | .identity ms => level ms
  | .fallback g source items => each (one g source) items

theorem plan_eq (p : IteratorInner.Program) :
    store (plan p) initial = p.run := by
  cases p with
  | repeatValues => exact repeated_eq _ _ _ _
  | identity => exact level_eq _
  | fallback g source _ => exact each_eq (one_eq g source) _ _

theorem run_iff {p : IteratorInner.Program} :
    Ends (plan p) initial () u ↔ IteratorInner.Passed p u := by
  rw [relation,store_iff,plan_eq,IteratorInner.run_iff]

def Complete (p : IteratorInner.Program) : Prop := ∃ z, Ends (plan p) initial () z

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorInner.Pass strict src ↔
    Accepted sys w IteratorInner.lexAll IteratorInner.parse strict src Complete := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,parse,pass⟩
    exact ⟨ts,p,lex,parse,z,run_iff.mpr pass⟩
  · rintro ⟨ts,p,lex,parse,z,ran⟩
    exact ⟨ts,p,z,lex,parse,run_iff.mp ran⟩

end JsProof.JSCert.Registered.IteratorFlat
