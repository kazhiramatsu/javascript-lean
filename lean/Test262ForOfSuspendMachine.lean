import Test262ForOfRead

/-!
Synchronous for-of with an outer literal-yield generator and one
yield or yield* inside its body. Both generators receive next with no
argument. A fresh delegate has the same nonempty source as the outer
iterator. Enter, leave, after-try and after-loop counters are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
inductive Place where
  | direct
  | attempt
  | handler (unreachable : Fault)
  | cleanup
  deriving DecidableEq, Lean.ToExpr

def Place.guarded : Place → Bool
  | .direct => false
  | _ => true

structure Code where
  first : Scalar
  tail : List Scalar
  place : Place
  star : Bool
  deriving DecidableEq, Lean.ToExpr

def Code.values (p : Code) := p.first :: p.tail

def Code.before (p : Code) : Scalar := if p.star then p.first else .undef

def Code.more (p : Code) : List Scalar := if p.star then p.tail else []

structure Marks where
  i : Nat := 0
  j : Nat := 0
  k : Nat := 0
  l : Nat := 0
  deriving DecidableEq

def Marks.enter (s : Marks) : Marks := {s with i := s.i + 1}

def Marks.leave (s : Marks) (p : Place) : Marks :=
  {s with j := s.j + 1,k := if p.guarded then s.k + 1 else s.k}

def Marks.finish (s : Marks) (p : Place) : Marks :=
  if p.guarded then {s with l := s.l + 1} else {s with k := s.k + 1}

inductive Event where
  | pull
  | bind (x : Scalar)
  | attempt
  | caught (e : Fault)
  | finallyBlock
  | enter
  | delegate
  | suspend (v : Scalar)
  | resume
  | leave
  | afterTry
  | finish
  deriving DecidableEq

def entry : Place → List Event
  | .direct => []
  | .attempt => [.attempt]
  | .handler _ => [.attempt,.caught .ordinary]
  | .cleanup => [.attempt,.finallyBlock]

def exitEvents (p : Place) : List Event :=
  if p.guarded then [.leave,.afterTry] else [.leave]

inductive Control where
  | ready (values : List Scalar)
  | suspended (assigned : Scalar) (outer inner : List Scalar)
  | completed
  deriving DecidableEq

structure State where
  status : Control
  marks : Marks := {}
  trace : List Event := []
  deriving DecidableEq

def Code.start (p : Code) : State := {status := .ready p.values}

def openRound (p : Code) (marks : Marks) (trace : List Event) :
    List Scalar → Pull × State
  | [] => (.done,⟨.completed,marks.finish p.place,trace ++ [.pull,.finish]⟩)
  | x :: xs =>
    let events := trace ++ [.pull,.bind x] ++ entry p.place ++ [.enter] ++
      (if p.star then [.delegate] else []) ++ [.suspend p.before]
    (.item p.before,⟨.suspended x xs p.more,marks.enter,events⟩)

def resume (p : Code) (s : State) : Pull × State :=
  match s.status with
  | .ready xs => openRound p s.marks s.trace xs
  | .suspended x xs (v :: inner) =>
    (.item v,⟨.suspended x xs inner,s.marks,s.trace ++ [.resume,.delegate,.suspend v]⟩)
  | .suspended _ xs [] =>
    let done := s.trace ++ [.resume] ++ (if p.star then [.delegate] else []) ++
      exitEvents p.place
    openRound p (s.marks.leave p.place) done xs
  | .completed => (.done,s)

/-- A suspended delegate with work left cannot reach either increment
after the yield. This applies to all ambient counter values. -/
theorem frozen (p : Code) (marks trace current xs v inner) :
    let s := State.mk (.suspended current xs (v :: inner)) marks trace
    (resume p s).1 = .item v ∧ (resume p s).2.marks = marks ∧
      (resume p s).2.status = .suspended current xs inner := ⟨rfl,rfl,rfl⟩

theorem entered (p : Code) (marks trace x xs) :
    let s := State.mk (.ready (x :: xs)) marks trace
    (resume p s).1 = .item p.before ∧
    (resume p s).2.marks = marks.enter ∧
    (resume p s).2.status = .suspended x xs p.more := ⟨rfl,rfl,rfl⟩

theorem later (p : Code) (marks trace x y ys) :
    let s := State.mk (.suspended x (y :: ys) []) marks trace
    (resume p s).1 = .item p.before ∧
    (resume p s).2.marks = (marks.leave p.place).enter ∧
    (resume p s).2.status = .suspended y ys p.more := ⟨rfl,rfl,rfl⟩

theorem final (p : Code) (marks trace x) :
    let s := State.mk (.suspended x [] []) marks trace
    (resume p s).1 = .done ∧
    (resume p s).2.marks = (marks.leave p.place).finish p.place ∧
    (resume p s).2.status = .completed ∧
    resume p (resume p s).2 = resume p s := ⟨rfl,rfl,rfl,rfl⟩

theorem catch_path (unreachable : Fault) (s : Counters) :
    let t := followed (.raised .ordinary) (.raised unreachable)
    handler (some .nothing) (t,s) = (blank,s.log (.caught .ordinary)) := rfl

theorem normal_finally (marks : Marks) :
    finallyExit blank (.normal (some (.num marks.j))) = blank := rfl

end JsProof.Test262.ForOf.Suspend
