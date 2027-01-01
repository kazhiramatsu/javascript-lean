import FlowAsyncDelegateDrain
import Test262AsyncParams

/-! Formal bindings, suspension and the live promise queue share a
    single machine. The promise component sees neither the lexical
    assignment history nor the pending generator suspension. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

def emptyHeap : AsyncDelegate.Store := {extra := {}, nodes := []}

def promises (m : Machine) (work : List Step := []) : AsyncDelegateComposition.World :=
  ⟨emptyHeap,m,work⟩

structure Frame where
  scope : World := {}
  suspended : Bool := false
  queue : AsyncDelegateComposition.World := promises ⟨none,{}⟩

abbrev Code := Flow.Plan Frame Unit (List Turn)

def port : Flow.Component AsyncDelegateComposition.World Unit (List Turn)
    Frame Unit (List Turn) where
  view w := w.queue
  put w q := {w with queue := q}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := id
  pack := id
  unpack := some
  roundtrip _ := rfl

def expansion : Flow.Expansion Frame Unit (List Turn) :=
  fun q => port.lift id (AsyncDelegateComposition.expansion q)

abbrev machine := Flow.plain expansion

theorem installed : port.Fits (Flow.plain AsyncDelegateComposition.expansion) machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {A : Type} {s t : Frame} {a : A} {next : Code A}

theorem port_iff {code : AsyncDelegateComposition.Code A} :
    Runs machine (port.lift id code) s a t ↔
      ∃ q, Runs (Flow.plain AsyncDelegateComposition.expansion) code s.queue a q ∧
        t = {s with queue := q} := by
  rw [installed.iff id]
  constructor
  · rintro ⟨_,q,ran,rfl,rfl⟩
    exact ⟨q,ran,rfl⟩
  · rintro ⟨q,ran,rfl⟩
    exact ⟨_,q,ran,rfl,rfl⟩

def insist (ok : Bool) (cont : Code A) : Code A :=
  if ok then cont else .blocked "async parameter assertion failed"

theorem insist_iff {b : Bool} :
    Runs machine (insist b next) s a t ↔ b = true ∧ Runs machine next s a t := by
  cases b with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun ran => ⟨rfl,ran⟩,And.right⟩

def select {B : Type} (input : Option B) (k : B → Code A) : Code A :=
  match input with
  | some v => k v
  | none => .blocked "missing parameter input"

theorem select_iff {B : Type} {input : Option B} {k : B → Code A} :
    Runs machine (select input k) s a t ↔
      ∃ v, input = some v ∧ Runs machine (k v) s a t := by
  cases input with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some v =>
    constructor
    · exact fun ran => ⟨v,rfl,ran⟩
    · rintro ⟨_,eq,ran⟩; cases eq; exact ran

end JsProof.Test262.AsyncParamsComposition
