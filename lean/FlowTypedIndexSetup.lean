import FlowTypedIndexQuery
import FlowSeries
import Test262TypedArrayIndexWorld

/-! Install prototype data and throwing accessors for the indexed read
and write tests. The read setup requires a previously absent key. The
setter setup uses the ordinary DefineOwnProperty preconditions directly. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexComposition
open TypedArrayIndex
open Objects (Descriptor Key Heap Object)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect sequence expansion fetch)
open Flow.Linear.Query (eval)
open TypedArrayFamily (Features Factory Visits visits_iff)
variable {a : Snapshot} {key : Key} {d : Option Descriptor} {q : Query}

def define (key : Key) (fields : Objects.Properties.Fields) (fresh : Bool) :
    Code Object Unit :=
  fetch (TypedArrayUpdate.numeric key) fun _ =>
    .read fun o =>
      Flow.Linear.require (fresh = true → o.own key = none) <|
        fetch (Objects.Properties.define o key fields) fun updated => .write updated (.done ())

theorem define_iff {o u : Object} {fields : Objects.Properties.Fields} {fresh : Bool} :
    Flow.Runs machine (define key fields fresh) o () u ↔
    (∃ n, Classified key (.numeric n)) ∧ (fresh = true → o.own key = none) ∧
      Objects.Properties.Applied o key fields u := by
  rw [define]
  constructor
  · intro ran
    cases route : TypedArrayUpdate.numeric key with
    | none => rw [route] at ran; cases ran
    | some n =>
      rw [route,Flow.Linear.fetch,Flow.Runs.read_iff,Flow.Linear.require_iff] at ran
      obtain ⟨valid,write⟩ := ran
      refine ⟨⟨n,TypedArrayUpdate.numeric_iff.mp route⟩,valid,?_⟩
      cases applied : Objects.Properties.define o key fields with
      | none => rw [applied] at write; cases write
      | some t =>
        rw [applied,Flow.Linear.fetch,Flow.Runs.write_iff] at write
        cases write; exact Objects.Properties.define_iff.mp applied
  · rintro ⟨⟨n,tag⟩,ok,update⟩
    rw [TypedArrayUpdate.numeric_iff.mpr tag,Flow.Linear.fetch,Flow.Runs.read_iff,
      Flow.Linear.require_iff,Objects.Properties.define_iff.mpr update]
    exact ⟨ok,.write .done⟩

def install (op : Override) : Code Object Unit := define op.key op.binding.fields true

theorem install_iff {xs : List Override} {o u : Object} :
    Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile install xs) o)
      (Flow.VM.start (.done ()) u) ↔ Installed xs o u := by
  rw [Flow.VM.execution_iff]
  induction xs generalizing o with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro done; cases done; rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,one,later⟩
      obtain ⟨⟨n,numeric⟩,empty,update⟩ := define_iff.mp one
      exact .cons numeric (empty rfl) update (ih.mp later)
    · intro done
      cases done with
      | cons numeric clear update rest =>
        exact ⟨_,define_iff.mpr ⟨⟨_,numeric⟩,fun _ => clear,update⟩,ih.mpr rest⟩

end JsProof.Test262.TypedArrayIndexComposition
