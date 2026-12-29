import Test262TypedRABWindowSaved

/-!
Schedule semantics with named slots for saved results. A mutation
updates only the shared source block. An expected throw is consumed by
assert.throws, and execution continues from the very same source block.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

inductive Steps (vs : Views) (e : Element) (le : Bool) :
    Locals → Buffer → Block → List (Action Query) → Prop where
  | done : Image e le s b → Steps vs e le env s b []
  | change : IteratorStable.Changed e le s b edit next →
      Steps vs e le env (edit.apply s) next rest → Steps vs e le env s b (.mutate edit::rest)
  | save : {q : Query} → q.use = .save → env q.view = none →
      Performed q (vs.get q.view) s e le b →
      Steps vs e le (install env q.view (binding q (vs.get q.view) s e b)) s b rest →
      Steps vs e le env s b (.observe q::rest)
  | lookup : {q : Query} → q.use = .savedValues → env q.view = some (.copy o) →
      o.resizable = false → Equal o le q.want →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)
  | length : {q : Query} → q.use = .savedLength n → env q.view = some (.view r) →
      (target r e b).length.getD 0 = n →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)
  | caught : {q : Query} → q.use = .raises → Rejected q (vs.get q.view) s e b →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)
  | current : {q : Query} → q.use = .current → Performed q (vs.get q.view) s e le b →
      Steps vs e le env s b rest → Steps vs e le env s b (.observe q::rest)

theorem steps {vs e le s b env m actions} (image : Image e le s b)
    (links : Aligned vs le m env) (valid : legal m actions = true)
    (ok : IteratorStable.check (test vs) s actions = true) :
    Steps vs e le env s b actions := by
  induction actions generalizing s b env m with
  | nil => exact .done image
  | cons a actions ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | mutate edit =>
      obtain ⟨next,update,after⟩ := IteratorStable.change (m:=edit) image head
      exact .change update (ih after links valid tail)
    | observe q =>
      have run := accepted head (format e).big
      rw [Query.accept] at run
      rw [legal] at valid
      cases use : q.use <;> rw [use] at valid run
      case current =>
        exact .current use (performed image run) (ih image links valid tail)
      case raises =>
        exact .caught use (rejected image use head) (ih image links valid tail)
      case save =>
        obtain ⟨vacant,rest⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨pass,shape⟩ := Bool.and_eq_true_iff.mp run
        have exec := performed (q:=q) (r:=vs.get q.view) image pass
        exact .save use (free links vacant) exec (ih image (inserted links (saved exec shape)) rest tail)
      case savedValues =>
        obtain ⟨known,rest⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨_,mem,fixed,read⟩ := retained links (of_decide_eq_true known)
        exact .lookup use mem fixed read (ih image links rest tail)
      case savedLength n =>
        obtain ⟨known,rest⟩ := Bool.and_eq_true_iff.mp valid
        have size := (IteratorResizeCallback.length_read image (vs.get q.view)).trans
          (of_decide_eq_true run)
        exact .length use (live links (of_decide_eq_true known)) size (ih image links rest tail)
end JsProof.Test262.TypedRABWindow
