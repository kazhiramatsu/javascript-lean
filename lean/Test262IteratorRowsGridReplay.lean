import Test262IteratorRowsGrid

/-! Up to five methods on each axis. Padding introduces only
identity steps on an empty pending list. Before every row verify
the original inner traversal and the preceding row's exact heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRows.Grid
open Objects
open IteratorTrace (Memory)
open IteratorGuest (loop)
open IteratorPlan (Apply)

def first (f : Apply → Trial) : State → Trial
  | ([],_) => fun _ h => some h
  | (a :: _,_) => f a

def reopen (qs : List Apply) (s : State) : State :=
  (if s.1.isEmpty then [] else qs,s.2)

def rest (s : State) (c : Ticket) : State := (s.1.tail,c.five.expand.2)

theorem advance {f : Apply → Trial} {qs : List Apply} {s : State} {c : Ticket}
    (ready : reopen qs s = c.start.expand)
    (done : loop (first f s) c.start.pending c.start.expand.2 = some c.five.expand.2) :
    step (row f qs) s = some (rest s c) := by
  change loop (first f s) c.start.expand.1 c.start.expand.2 = some c.five.expand.2 at done
  rw [← ready] at done
  obtain ⟨as,h⟩ := s
  cases as with
  | nil =>
    have same : h = c.five.expand.2 := Option.some.inj done
    rw [step,rest]
    exact congrArg (fun u => some ([],u)) same
  | cons a as =>
    have ran : row f qs a h = some c.five.expand.2 := done
    rw [step,ran]
    rfl

structure Checkpoints where
  cls : ObjectId
  a : Ticket
  b : Ticket
  c : Ticket
  d : Ticket
  e : Ticket
  deriving Lean.ToExpr

def Checkpoints.start (z : Checkpoints) (qs : List Apply) : State := (qs,z.a.start.expand.2)
def Checkpoints.second (z : Checkpoints) (qs : List Apply) := rest (z.start qs) z.a
def Checkpoints.third (z : Checkpoints) (qs : List Apply) := rest (z.second qs) z.b
def Checkpoints.fourth (z : Checkpoints) (qs : List Apply) := rest (z.third qs) z.c
def Checkpoints.fifth (z : Checkpoints) (qs : List Apply) := rest (z.fourth qs) z.d
def Checkpoints.last (z : Checkpoints) (qs : List Apply) := rest (z.fifth qs) z.e

def proposeRow (f : Apply → Trial) (qs : List Apply) (s : State) : Option (Ticket × State) := do
  let (c,h) ← IteratorRows.propose (first f s) (reopen qs s)
  return (c,s.1.tail,h)

def propose (origin : Memory) (qs : List Apply) (actions : Actions) : Option Checkpoints := do
  let (cls,h) ← prepare origin qs
  let row := proposeRow (actions cls) qs
  let (a,s) ← row (qs,h)
  let (b,s) ← row s
  let (c,s) ← row s
  let (d,s) ← row s
  let (e,s) ← row s
  guard s.1.isEmpty
  return ⟨cls,a,b,c,d,e⟩

theorem replay {origin : Memory} {qs : List Apply} {actions : Actions} {z : Checkpoints}
    (init : prepare origin qs = some (z.cls,(z.start qs).2))
    (a : step (row (actions z.cls) qs) (z.start qs) = some (z.second qs))
    (b : step (row (actions z.cls) qs) (z.second qs) = some (z.third qs))
    (c : step (row (actions z.cls) qs) (z.third qs) = some (z.fourth qs))
    (d : step (row (actions z.cls) qs) (z.fourth qs) = some (z.fifth qs))
    (e : step (row (actions z.cls) qs) (z.fifth qs) = some (z.last qs))
    (endOfRows : (z.last qs).1 = []) : (execute origin qs actions).isSome = true := by
  have finished : loop (row (actions z.cls) qs) (z.last qs).1 (z.last qs).2 =
      some (z.last qs).2 := by rw [endOfRows]; rfl
  have ran := step_back a (step_back b (step_back c (step_back d (step_back e finished))))
  have eq : execute origin qs actions = some (z.last qs).2 := by
    rw [execute,init]
    exact ran
  rw [eq]
  rfl

end JsProof.Test262.IteratorRows.Grid
