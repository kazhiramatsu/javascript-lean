import Test262IteratorSavedSliceValue

/-!
An ordered script can save each declared result once. Byte-level
writes and resize operations leave the saved environment unchanged.
An earlier declaration is required for every retained observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)


def Vacant (m : Expectations) (env : Saved) :=
  ∀ x, m x = none → env x = none

theorem extends_env {m : Expectations} {env : Saved} {x : Name} {xs v}
    (old : Vacant m env) : Vacant (install m x xs) (install env x v) := by
  intro y gone
  by_cases same : y = x
  · rw [install,ite_eq_left same] at gone
    cases gone
  · rw [install,ite_eq_right same] at gone ⊢
    exact old y gone

inductive Steps (vs : Views) (e : Element) (le : Bool) :
    Saved → Buffer → Block → List (Action Query) → Prop where
  | done : Image e le s b → Steps vs e le env s b []
  | change : IteratorStable.Changed e le s b edit next →
      Steps vs e le env (edit.apply s) next rest → Steps vs e le env s b (.mutate edit::rest)
  | save : {q : Query} → q.use = .save → env q.view = none → Taken vs e le s b q i h →
      Steps vs e le (install env q.view (i,h)) s b rest →
      Steps vs e le env s b (.observe q::rest)
  | lookup : {q : Query} → q.use = .lookup → env q.view = some (i,h) → Equal h i q.want →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)
  | fresh : {q : Query} → q.use = .current → Taken vs e le s b q i h →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)

theorem steps {vs e le s b env m actions} (image : Image e le s b)
    (links : Aligned m env) (vacant : Vacant m env) (valid : legal m actions = true)
    (ok : IteratorStable.check (test vs) s actions = true) :
    Steps vs e le env s b actions := by
  induction actions generalizing s b env m with
  | nil => exact .done image
  | cons a actions ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | mutate edit =>
      obtain ⟨next,update,after⟩ := IteratorStable.change (m:=edit) image head
      exact .change update (ih after links vacant valid tail)
    | observe q =>
      rw [legal] at valid
      cases use : q.use with
      | current =>
        rw [use] at valid
        obtain ⟨_,_,done⟩ := taken (vs:=vs) (q:=q) image (by rw [use];intro bad;cases bad) head
        exact .fresh use done (ih image links vacant valid tail)
      | save =>
        rw [use] at valid
        obtain ⟨free,legalTail⟩ := Bool.and_eq_true_iff.mp valid
        have fresh : m q.view = none := by
          cases old : m q.view with
          | none => rfl
          | some xs => rw [old] at free;cases free
        obtain ⟨i,h,done⟩ := taken (vs:=vs) (q:=q) image (by rw [use];intro bad;cases bad) head
        exact .save use (vacant q.view fresh) done
          (ih image (inserted links done.expected) (extends_env vacant) legalTail tail)
      | lookup =>
        rw [use] at valid
        obtain ⟨key,rest⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨_,_,slot,read⟩ := links q.view q.want (of_decide_eq_true key)
        exact .lookup use slot read (ih image links vacant rest tail)
end JsProof.Test262.IteratorSavedSlice
