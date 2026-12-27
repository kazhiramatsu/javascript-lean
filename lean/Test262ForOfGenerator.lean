import Test262ForOfEffects

/-!
Finite synchronous generators. Yield reaches a suspended state.
The next invocation continues the remaining sequence. Early return
executes the pending finally, skipping any trailing throw. The finalizer
can only increment its counter and cannot itself suspend or throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
/-- A finite sequence of literal yields followed by either fall-through or
an unconditional throw. A generator can enclose the sequence in a try
with one increment in finally. -/
structure Source where
  values : List Scalar
  poison : Option Fault
  cleanup : Bool := false
  deriving DecidableEq, Lean.ToExpr

inductive Stage where
  | initial | suspended | completed
  deriving DecidableEq, Lean.ToExpr

structure Cursor where
  stage : Stage
  code : Source
  opened : Nat := 0
  finalized : Nat := 0
  returns : Nat := 0
  deriving DecidableEq

def Cursor.start (code : Source) : Cursor := { stage := .initial,code }

def Cursor.enter (g : Cursor) : Cursor :=
  if g.stage = .initial then {g with opened := g.opened+1} else g

def Cursor.endBody (g : Cursor) : Cursor :=
  {g with
    stage := .completed
    code := {g.code with values := []}
    finalized := if g.code.cleanup then g.finalized+1 else g.finalized}

def Cursor.pull (g : Cursor) : Pull × Cursor :=
  if g.stage = .completed then (.done,g)
  else match g.code.values with
    | [] =>
      match g.code.poison with
      | some e => (.failed e,g.enter.endBody)
      | none => (.done,g.enter.endBody)
    | x :: xs =>
      (.item x,{g.enter with stage := .suspended,code := {g.code with values := xs}})

/-- return(undefined) skips instructions after yield. A suspended start
receives return before the generator body has started. -/
def Cursor.close (g : Cursor) : Cursor :=
  let marked := {g with returns := g.returns+1}
  match g.stage with
  | .suspended => marked.endBody
  | .completed => marked
  | .initial => {marked with stage := .completed,code := {g.code with values := []}}

theorem close_suspended (g : Cursor) (paused : g.stage = .suspended) :
    g.close.stage = .completed ∧ g.close.returns = g.returns+1 ∧
    g.close.opened = g.opened ∧
    g.close.finalized = (if g.code.cleanup then g.finalized+1 else g.finalized) ∧
    g.close.pull = (.done,g.close) := by
  rw [Cursor.close,paused]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem after_close (g : Cursor) :
    g.close.pull = (.done,g.close) ∧ g.close.close.finalized = g.close.finalized := by
  have finished : g.close.stage = .completed := by
    rw [Cursor.close]
    cases h : g.stage <;> first | rfl | exact h
  constructor
  · rw [Cursor.pull,finished,ite_eq_left rfl]
  · generalize eq : g.close = x at finished ⊢
    rw [Cursor.close,finished]

theorem interrupt (v : Scalar) (xs : List Scalar) (post : Option Fault) (cleanup) :
    let g := Cursor.start ⟨v :: xs,post,cleanup⟩
    let t := g.pull.2
    g.opened = 0 ∧ g.pull.1 = .item v ∧ t.stage = .suspended ∧ t.opened = 1 ∧
    t.finalized = 0 ∧ t.close.opened = 1 ∧ t.close.returns = 1 ∧
    t.close.finalized = (if cleanup then 1 else 0) ∧ t.close.pull.1 = .done :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Body state is disjoint from the iterator. The loop can read the
suspended cursor and alter its own state, but cannot call the generator
or replace any of its methods. -/
structure Client (S : Type) where
  generator : Cursor
  localState : S
  deriving DecidableEq

abbrev Body (S : Type) := Scalar → Cursor → S → Exit × S

variable {S : Type}

def generator (body : Body S) : Engine (Client S) where
  pull w :=
    let (result,g) := w.generator.pull
    (result,⟨g,w.localState⟩)
  body x w :=
    let (e,t) := body x w.generator w.localState
    (e,⟨w.generator,t⟩)
  cleanup := {
    get := fun s => (.callable,s)
    call := fun w => (.object,⟨w.generator.close,w.localState⟩) }

theorem stage_pull {g t : Cursor} {x}
    (pull : g.pull = (.item x,t)) :
    t.stage = .suspended ∧ g.code.values = x :: t.code.values := by
  rw [Cursor.pull] at pull
  split at pull
  · cases pull
  · cases h : g.code.values with
    | nil =>
      rw [h] at pull
      cases hp : g.code.poison <;> rw [hp] at pull <;> cases pull
    | cons v xs =>
      rw [h] at pull
      cases pull
      exact ⟨rfl,rfl⟩

theorem generated_step (body : Body S) {g h x} (labels : List String) (v : Scalar)
    (localState : S) (pull : Cursor.pull g = (.item x,h)) :
    let w := Client.mk h localState
    let (e,t) := body x h localState
    (generator body).step labels v ⟨g,localState⟩ =
      (generator body).after labels v e ⟨w.generator,t⟩ :=
  body_step labels v (t := ⟨h,localState⟩) (x := x) (by
    change (g.pull.1,Client.mk g.pull.2 localState) = _
    rw [pull]) rfl

theorem generator_closed {body : Body S} {n v s r pending}
    (run : Execution (generator body) [] n v s r)
    (why : r.why = .closed pending) :
    r.exit = pending ∧ r.state.generator.stage = .completed ∧
    r.state.generator.pull = (.done,r.state.generator) := by
  obtain ⟨_,_,z,_,_,last⟩ := run.effects
  rw [Last,why] at last
  obtain ⟨x,a,e,b,pull,bodyDone,_,_,closed⟩ := last
  have cursor : z.generator.pull = (.item x,a.generator) :=
    congrArg (fun p => (p.1,p.2.generator)) pull
  have same : a.generator = b.generator :=
    congrArg (fun p => p.2.generator) bodyDone
  have suspended := (stage_pull cursor).1
  rw [same] at suspended
  have result : pending = r.exit := congrArg Prod.fst closed
  have final : b.generator.close = r.state.generator :=
    congrArg (fun p => p.2.generator) closed
  rw [← final]
  exact ⟨result.symm,(close_suspended _ suspended).1,(after_close _).1⟩

end JsProof.Test262.ForOf
