import FlowAsyncGenAccept
import FlowWriteBody
import Test262AsyncForWrite

/-! A shared continuation stack with separate assignment, generator and
    outer FIFO requests. Entering the assignment component uses a scratch
    binding state. The input snapshot is retained by the driver and
    restored with the actual assignment result in the completion stage. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Program Exit)
open Destructuring (State)
open Flow (Runs)

inductive Request where
  | assign (task : BindingComposition.Task)
  | generator (p : AsyncGen.Program)
  | drain

inductive Response where
  | assign (value : Exit)
  | generator (tasks : List Job)
  | drained (tasks : List Job)

abbrev Code := Flow.Plan World Request Response
abbrev System := Flow.System World Request Response

def data : Flow.Component State BindingComposition.Task Exit World Request Response where
  view w := w.start.data
  put w d := {w with start := {w.start with data := d}}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := .assign
  pack := .assign
  unpack | .assign r => some r | _ => none
  roundtrip _ := rfl

def core (q : AsyncGen.Program) :
    Flow.Component AsyncGen.World Unit (List Job) World Request Response where
  view w := w.core
  put w t := {w with core := t}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send _ := .generator q
  pack := .generator
  unpack | .generator js => some js | _ => none
  roundtrip _ := rfl

structure Installed (m : System) : Prop where
  binding : data.Fits BindingComposition.machine m
  async : ∀ q, (core q).Fits (AsyncGenComposition.machine q) m

def Implements (m : System) (code : Code Unit) (result : Option World) : Prop :=
  ∀ {s t}, Runs m code s () t ↔ result = some t

def select {A : Type} (o : Option A) (k : A → Code Unit) : Code Unit :=
  match o with
  | none => .blocked "unsupported async assignment"
  | some x => k x

def finish (w : World) : Code Unit := .write w (.done ())

variable {m : System} {A : Type} {code : Code Unit} {result : Option World}

theorem Implements.blocked {msg : String} : Implements m (.blocked msg) none := by
  intro s t
  constructor <;> intro bad <;> cases bad

theorem Implements.finish (t : World) : Implements m (finish t) (some t) := by
  intro s u
  rw [AsyncForWriteComposition.finish,Runs.write_iff,Runs.done_iff,and_iff_right rfl,
    Option.some.injEq]

theorem Implements.select {o : Option A} {k : A → Code Unit} {f : A → Option World}
    (ok : ∀ x, Implements m (k x) (f x)) : Implements m (select o k) (o >>= f) := by
  cases o with
  | none => exact blocked
  | some x => exact ok x

theorem Implements.write (s : World) (ok : Implements m code result) :
    Implements m (.write s code) result := fun {_ _} => Runs.write_iff.trans ok

def assign (d : State) (inner : BindingComposition.Code A)
    (k : Except Destructuring.Error A → State → Code Unit) : Code Unit :=
  .read fun w =>
    .write (data.put w d) <|
      (data.lift id inner).bind fun out => .read fun u => k out u.start.data

theorem Installed.assign (fit : Installed m) {d : State} {inner : BindingComposition.Code A}
    {a : Destructuring.Action A} {k : Except Destructuring.Error A → State → Code Unit}
    {f : Except Destructuring.Error A × State → Option World}
    (head : BindingComposition.Exact BindingComposition.machine inner a)
    (tail : ∀ r u, Implements m (k r u) (f (r,u))) :
    Implements m (assign d inner k) (a.run d >>= f) := by
  intro s t
  rw [AsyncForWriteComposition.assign,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨r,w,ran,cont⟩
    obtain ⟨out,v,step,rfl,rfl⟩ := (fit.binding.iff id).mp ran
    have eq : a.run d = some (out,v) := head.mp step
    rw [eq]
    exact (tail out v).mp (Runs.read_iff.mp cont)
  · cases hit : a.run d with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨r,v⟩ := pair
      exact fun h => ⟨r,_,fit.binding.forward id (head.mpr hit) (data.read_put s d),
        .read ((tail r v).mpr h)⟩

def generator (q : AsyncGen.Program) (w : World) (inner : AsyncGenComposition.Action) :
    Code Unit :=
  .write w ((core q).lift id inner)

theorem Installed.generator (fit : Installed m) (q : AsyncGen.Program) (w : World)
    {inner : AsyncGenComposition.Action} {op : Option AsyncGen.World}
    (ok : AsyncGenComposition.Exact inner w.core op) :
    Implements m (generator q w inner) (do
      let c ← op
      return {w with core := c}) := by
  intro s t
  rw [AsyncForWriteComposition.generator,Runs.write_iff,(fit.async q).iff]
  constructor
  · rintro ⟨⟨⟩,c,run,_,rfl⟩
    rw [ok.mp run]
    rfl
  · cases hit : op with
    | none => intro bad; cases bad
    | some c =>
      intro h
      cases h
      exact ⟨(),c,ok.mpr hit,rfl,rfl⟩

end JsProof.Test262.AsyncForWriteComposition
