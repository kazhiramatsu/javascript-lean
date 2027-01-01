import FlowBindingFile
import FlowQueue
import Test262AsyncBinding

/-!
Parameter initialization and FIFO jobs share a single stack. A binding
request only sees the data realm. A reaction has the whole world and
can settle a promise or report to the host. Both machines retain their
original request and result types at the boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingLifecycle
open AsyncBinding (World Tag Main launched engine reported history)
open Destructuring (State)
open Flow (Runs Component)

abbrev Jobs := List (Async.Job Tag)
abbrev Request := Sum BindingComposition.Task Unit
abbrev Reply := Sum BindingComposition.Reply Jobs
abbrev Code (A : Type) := Flow.Plan World Request Reply A

def bindings : Component State BindingComposition.Task BindingComposition.Reply
    World Request Reply where
  view := World.data
  put := fun w s => {w with data := s}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .inl
  pack := .inl
  unpack := fun
    | .inl r => some r
    | .inr _ => none
  roundtrip := fun _ => rfl

def queue : Component World Unit Jobs World Request Reply where
  view := id
  put := fun _ w => w
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .inr
  pack := .inr
  unpack := fun
    | .inr r => some r
    | .inl _ => none
  roundtrip := fun _ => rfl

def expansion (p : AsyncBinding.Program) : Flow.Expansion World Request Reply
  | .inl request => bindings.lift bindings.pack (BindingComposition.expansion request)
  | .inr request => queue.lift queue.pack (QueueComposition.expansion (engine p) request)

def machine (p : AsyncBinding.Program) := Flow.plain (expansion p)

theorem data_part (p : AsyncBinding.Program) :
    bindings.Fits BindingComposition.machine (machine p) := ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem job_part (p : AsyncBinding.Program) :
    queue.Fits (QueueComposition.machine (engine p)) (machine p) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def dispatch (code : BindingComposition.Code Unit) : Code BindingComposition.Reply :=
  bindings.lift id code

def drain : Code Jobs := queue.lift id QueueComposition.drain

variable {p : AsyncBinding.Program} {w z : World} {r : BindingComposition.Reply} {jobs : Jobs}

theorem data_iff {x : BindingComposition.Code Unit} {a : Destructuring.Action Unit}
    (translated : BindingComposition.Exact BindingComposition.machine x a) :
    Runs (machine p) (dispatch x) w r z ↔
      a.run w.data = some (r,z.data) ∧ {w with data := z.data} = z := by
  rw [dispatch,(data_part p).runs_iff,translated]
  rfl

theorem jobs_iff :
    Runs (machine p) drain w jobs z ↔ Reactions.Runs (engine p) w jobs z := by
  rw [drain,(job_part p).runs_iff,QueueComposition.runs_iff]
  exact and_iff_left rfl

open BindingComposition in
def create (p : AsyncBinding.Program) : BindingComposition.Code Unit :=
  let c := p.call
  next (atomStep (Destructuring.require c.site.generator)) fun _ =>
    next (sequence .setup c.setup) fun _ =>
      next (atomStep (Destructuring.publishHolder c.site)) fun _ =>
        next (atomStep (Destructuring.enter c.site)) fun _ =>
          next (atomStep (Destructuring.expression "" c.argument)) fun v =>
            next (atomStep (Destructuring.invokeSite c.site)) fun _ =>
              next (atomStep (Destructuring.scope c)) fun _ =>
                next (destructure c.pattern v) fun _ =>
                  atomStep (Destructuring.log .suspended)

open BindingComposition in
theorem create_exact (p : AsyncBinding.Program) :
    Exact BindingComposition.machine (create p) (AsyncBinding.create p) := by
  rw [create,AsyncBinding.create,AsyncBinding.params]
  apply chain (atomic _)
  intro _
  apply chain (sequence_exact setup_exact _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (binding_exact _ _)
  intro _
  exact atomic _

def initial (p : AsyncBinding.Program) : World :=
  { data := Destructuring.entryState p.call }

def fresh (d : State) : World := {data := d}

theorem start_iff :
    Runs (machine p) (dispatch (create p)) (initial p) r z ↔
      ∃ d, p.start = some (r,d) ∧ fresh d = z := by
  rw [data_iff (create_exact p)]
  constructor
  · rintro ⟨h,e⟩; exact ⟨_,h,e⟩
  · rintro ⟨d,h,rfl⟩; exact ⟨h,rfl⟩

theorem body_iff {h : Bool} {ready : State} :
    Runs (machine p) (dispatch (BindingComposition.body h p.call)) (fresh ready) r z ↔
      ∃ d, (Destructuring.runBody h p.call).run ready = some (r,d) ∧ fresh d = z := by
  rw [data_iff (BindingComposition.body_exact _ _)]
  constructor
  · rintro ⟨hit,e⟩; exact ⟨_,hit,e⟩
  · rintro ⟨d,hit,rfl⟩; exact ⟨hit,rfl⟩

end JsProof.Test262.BindingLifecycle
