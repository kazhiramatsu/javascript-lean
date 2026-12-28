import Test262ClassicForUpdateExact

/-!
The history is newest first. Pure prefix and postfix updates in
the increment position have the same effect. In the body their result
values differ. A discarded async arrow allocation invokes no body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForUpdate
open ClassicFor (Action Execution Final Loop skip)
open ForOf (Exit Scalar)
open JsProof.Values (Datum Number)

structure Frame where
  i : Nat := 0
  j : Nat := 0
  first : Bool := true
  x : Scalar := .undef
  arrows : Nat := 0
  events : List Event := []
  deriving DecidableEq

def Frame.mark (s : Frame) (event : Event) :=
  {s with events := event :: s.events}

def Frame.update (s : Frame) (op : Op) : Frame :=
  {(s.mark (.arithmetic op s.i)) with i := op.eval s.i}

def Frame.branch (s : Frame) (op : Relation) (rhs : Nat) :=
  (op.test s.i rhs,s.mark (.compare op s.i rhs))

def Frame.count (s : Frame) :=
  {(s.mark (.arithmetic .up s.j)) with j := s.j+1}

inductive Head where
  | start (i : Nat) (resetJ : Bool)
  | createArrow
  | declaration
  deriving Lean.ToExpr

def Head.enter : Head → Frame → Frame
  | .start i clear,s => {s with i := i,j := if clear then 0 else s.j}
  | .createArrow,s => {(s.mark .closure) with arrows := s.arrows+1}
  | .declaration,s => s.mark .declaration

inductive Test where
  | numeric (rel : Relation) (k : Nat)
  | flag
  deriving Lean.ToExpr

def Test.run (t : Test) : Action Frame Objects.Value := fun s =>
  let pair := match t with
    | .numeric rel k => s.branch rel k
    | .flag => (s.first,s.mark (.flag s.first))
  (.ok (.primitive (.flag pair.1)),pair.2)

inductive Body where
  | blank
  | post
  | pre
  | declareAndAdd
  | multiplyBreak (factor : Nat)
  | multiplyGuard (factor target : Nat)
  deriving Lean.ToExpr

def Body.run (b : Body) (s : Frame) : Exit × Frame :=
  match b with
  | .blank => (.normal none,s)
  | .post => (.normal (some (.num s.j)),s.count)
  | .pre => (.normal (some (.num (s.j+1))),s.count)
  | .declareAndAdd =>
      (.normal (some (.num (s.j+1))),(s.mark .declaration).count)
  | .multiplyBreak k =>
    let t := s.update (.scale k)
    ((Exit.stop none none).fill (some (.num t.i)),t)
  | .multiplyGuard k target =>
    let pair := (s.update (.scale k)).branch .eq target
    if pair.1 then (.raised (.test none),pair.2)
    else (.normal (some .undef),pair.2)

inductive Update where
  | numeric (op : Op)
  | off
  deriving Lean.ToExpr

def Update.run : Update → Frame → Frame
  | .numeric op,s => s.update op
  | .off,s => {s with first := false}

structure Cycle where
  head : Head
  test : Test
  body : Body
  update : Update
  deriving Lean.ToExpr

def Cycle.loop (c : Cycle) : Loop Frame where
  init s := (.ok (),c.head.enter s)
  copy := skip
  test := c.test.run
  body := c.body.run
  increment s := (.ok (),c.update.run s)

/-- When entered, multiplication followed by break skips even a
nontrivial update. Its product fills the empty completion slot. -/
theorem break_now (k : Nat) (s : Frame) (v : Scalar) (test : Test)
    (head : Head) (inc : Update) :
    (Cycle.loop ⟨head,test,.multiplyBreak k,inc⟩).after [] v
      ((Body.multiplyBreak k).run s).1 ((Body.multiplyBreak k).run s).2 =
        .done ⟨.body,.stop none (some (.num (s.i*k))),s.update (.scale k)⟩ := rfl

theorem repeated_var (s : Frame) :
    ((Body.declareAndAdd.run (Head.declaration.enter s)).2.x = s.x) ∧
    ((Body.declareAndAdd.run (Head.declaration.enter s)).2.j = s.j+1) :=
  ⟨rfl,rfl⟩

theorem allocate_only (s : Frame) :
    Head.createArrow.enter s = {s with arrows := s.arrows+1,events := .closure :: s.events} :=
  rfl

end JsProof.Test262.ClassicForUpdate
