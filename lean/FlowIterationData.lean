import FlowBindingFile
import FlowJobQueue
import Test262AsyncForBinding

/-!
A for-await reaction shares the job stack with the pattern evaluator.
The input reference is fixed by the carrier. The data component is
staged during the synchronous call. On return its *new* state is stored
in the completion stage without changing the original input snapshot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IterationComposition
open AsyncForBinding (World Job Exit)
open Destructuring (State)
open Flow (Runs Component)

abbrev Requests := Sum BindingComposition.Task Unit
abbrev Replies := Sum Exit (List Job)
abbrev Code (A : Type) := Flow.Plan World Requests Replies A
abbrev Machine := Flow.System World Requests Replies

def data : Component State BindingComposition.Task Exit World Requests Replies where
  view := fun w => w.start.data
  put := fun w d => {w with start := {w.start with data := d}}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .inl
  pack := .inl
  unpack := fun
    | .inl r => some r
    | .inr _ => none
  roundtrip := fun _ => rfl

def Completes (m : Machine) (x : Code Unit) (out : Option World) : Prop :=
  ∀ {s t}, Runs m x s () t ↔ out = some t

def commit : Option World → Code Unit
  | none => .blocked "unsupported iteration result"
  | some t => .write t (.done ())

def select (o : Option A) (k : A → Code Unit) : Code Unit :=
  match o with
  | none => .blocked "unsupported iteration step"
  | some x => k x

def enter (d : State) (inner : BindingComposition.Code Unit)
    (k : Exit → State → Code Unit) : Code Unit :=
  .read fun w =>
    .write (data.put w d) <|
      (data.lift id inner).bind fun out => .read fun u => k out u.start.data

variable {A : Type} {m : Machine}

theorem committed (result : Option World) : Completes m (commit result) result := by
  intro s t
  cases result with
  | none => constructor <;> intro bad <;> cases bad
  | some t =>
    rw [commit,Runs.write_iff,Runs.done_iff,Option.some.injEq]
    exact and_iff_right rfl

theorem selected {o : Option A} {k : A → Code Unit} {f : A → Option World}
    (ok : ∀ x, Completes m (k x) (f x)) : Completes m (select o k) (o >>= f) := by
  cases o with
  | none =>
    intro s t
    constructor <;> intro bad <;> cases bad
  | some x => exact ok x

theorem entered {d : State} {inner : BindingComposition.Code Unit}
    {a : Destructuring.Action Unit} {k : Exit → State → Code Unit}
    {f : Exit × State → Option World}
    (fit : data.Fits BindingComposition.machine m)
    (head : BindingComposition.Exact BindingComposition.machine inner a)
    (tail : ∀ r u, Completes m (k r u) (f (r,u))) :
    Completes m (enter d inner k) (a.run d >>= f) := by
  intro s t
  rw [enter,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨out,w,ran,cont⟩
    obtain ⟨r,v,step,rfl,rfl⟩ := (fit.iff id).mp ran
    have eq : a.run d = some (r,v) := head.mp step
    rw [eq]
    exact (tail r v).mp (Runs.read_iff.mp cont)
  · cases hit : a.run d with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨r,v⟩ := pair
      exact fun h => ⟨r,_,fit.forward id (head.mpr hit) (data.read_put s d),
        .read ((tail r v).mpr h)⟩

open BindingComposition in
def pattern (p : AsyncForBinding.Program) (h : Bool) (ref : Nat) :
    BindingComposition.Code Unit :=
  next (atomStep (Destructuring.scope p.loop)) fun _ =>
    next (destructure p.loop.pattern (.obj ref)) fun _ => body h p.loop

open BindingComposition in
theorem pattern_exact (p : AsyncForBinding.Program) (h : Bool) (ref : Nat) :
    Exact BindingComposition.machine (pattern p h ref) (AsyncForBinding.binding p h ref) := by
  rw [pattern,AsyncForBinding.binding]
  apply chain (atomic _)
  intro _
  exact chain (binding_exact _ _) fun _ => body_exact _ _

def item (p : AsyncForBinding.Program) (h : Bool) (s : World) : Code Unit :=
  match s.stage with
  | .waiting =>
    enter s.start.data (pattern p h s.start.ref) fun r d =>
      select (AsyncForBinding.advance p s.core d r) fun c =>
        commit (some {s with core := c, stage := .bound r d})
  | _ => .blocked "binding already consumed"

theorem item_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (h : Bool) (s : World) :
    Completes m (item p h s) (AsyncForBinding.bindInput p h s) := by
  rw [item, AsyncForBinding.bindInput]
  cases s.stage with
  | waiting =>
    apply entered fit (pattern_exact _ _ _)
    intro r d
    apply selected
    intro c
    exact committed _
  | _ =>
    intro u v
    constructor <;> intro bad <;> cases bad

end JsProof.Test262.IterationComposition
