import Test262ClassicForCellsCell
import Test262ClassicForCost

/-!
Initializers, the first copy, test-side writes and captures, body assignment, the second copy and the update follow ForBodyEvaluation. Assignment before the final false test is retained. A function-valued statement result is carried separately from the scalar projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCells
open ClassicFor (Action Final Loop skip)
open ForOf (Exit Scalar)
open ForOf.Lexical (Address Answer Atom Closure globals)

inductive Form where
  | boundary (first second : Atom)
  | change (before next : Atom)
  | opening (outside inside : Atom)
  | closing (outside inside : Atom)
  deriving Lean.ToExpr

inductive Site where
  | before | decl | test | body | update | first | second | outside
  deriving DecidableEq, Lean.ToExpr

abbrev Table := List (Site × Closure)

def lookup (which : Site) : Table → Option Closure
  | [] => none
  | (atSite,f) :: more => if which = atSite then some f else lookup which more

structure State where
  cell : Cell
  probes : Table := []
  enabled : Bool := true
  carried : Option Closure := none

def State.capture (s : State) (which : Site) : State :=
  { s with probes := (which,s.cell.capture) :: s.probes }

def State.invoke (s : State) : Site → Option Answer
  | .outside => s.cell.leave
  | which => (lookup which s.probes).bind fun f => f.invoke s.cell.memory

def State.address (s : State) (which : Site) : Option Address :=
  (lookup which s.probes).bind fun f => AsyncNamedScope.get (none :: f.env)

def launch (f : Form) : State :=
  match f with
  | .boundary x _ | .change x _ => ⟨.start none false x,[],true,none⟩
  | .closing outside inside => ⟨.start (some outside) false inside,[],true,none⟩
  | .opening outside inside =>
    ⟨.start (some outside) false inside,[(.before,⟨globals,.returning⟩)],true,none⟩

def prepare (f : Form) (s : State) : State :=
  match f with
  | .change .. => s.capture .before
  | .opening .. => s.capture .decl
  | _ => s

def copy (s : State) : State := {s with cell := s.cell.copy}

def State.write (s : State) (v : Atom) : State :=
  {s with cell := {s.cell with value := v}}

theorem write_allowed (s : State) (v : Atom) (mutable : s.cell.fixed = false) :
    s.cell.write v = some (s.write v).cell := by
  rw [Cell.write,ite_eq_right (by rw [mutable];decide)]
  rfl

def flag (b : Bool) : Atom := .primitive (.flag b)

/-- Only the truth value of the returned function is used by the loop.
Its concrete lexical environment is retained by the assignment. -/
def test (f : Form) (s : State) : Atom × State :=
  match f with
  | .boundary .. => (flag (lookup .second s.probes).isNone,s)
  | .closing .. => (flag s.enabled,s.capture .test)
  | .opening .. =>
    if s.enabled then (.object 0,s.capture .test) else (flag false,s)
  | .change _ x =>
    if s.enabled then (.object 0,(s.write x).capture .test) else (flag false,s)

/-- The scalar control machine has no function payload. The exact last
function is stored in the carried component when evaluating the if arm. -/
def body (f : Form) (s : State) : Exit × State :=
  match f with
  | .boundary .. =>
    let which := if (lookup .first s.probes).isNone then Site.first else .second
    (.normal none,{s.capture which with carried := some s.cell.capture})
  | _ => (.normal (some (.bool false)),{s.capture .body with enabled := false})

def update (f : Form) (s : State) : State :=
  match f with
  | .boundary _ x => s.write x
  | _ => s.capture .update

def loop (f : Form) : Loop State :=
  ⟨fun s => (.ok (),prepare f s),fun s => (.ok (),copy s),
   fun s => let (a,t) := test f s; (.ok a,t),
   body f,fun s => (.ok (),update f s)⟩

def steps : Form → Nat
  | .boundary .. => 3
  | _ => 2

def result (f : Form) : Final State :=
  let s := copy (prepare f (launch f))
  let next := update f (copy (body f (test f s).2).2)
  match f with
  | .boundary .. =>
    let last := update f (copy (body f (test f next).2).2)
    ⟨.test,.normal (some .undef),(test f last).2⟩
  | _ => ⟨.test,.normal (some (.bool false)),(test f next).2⟩

theorem run (f : Form) :
    ClassicFor.run (loop f) [] (steps f) (launch f) = some (result f) := by
  cases f <;> rfl

theorem executed (f : Form) :
    ∃ n, n ≤ steps f ∧ ClassicFor.Execution (loop f) [] n (launch f) (result f) :=
  ClassicFor.run_iff.mp (run f)

theorem exact (f : Form) : ClassicFor.Execution (loop f) [] (steps f) (launch f) (result f) := by
  obtain ⟨n,le,ok⟩ := executed f
  have miss : ClassicFor.run (loop f) [] (steps f - 1) (launch f) = none := by
    cases f <;> rfl
  have gt := (ok.exact _).2.mp miss
  have lower : steps f ≤ n := by
    have pos : 0 < steps f := by cases f <;> simp only [steps] <;> decide
    rw [← Nat.sub_add_cancel pos]
    exact gt
  cases Nat.le_antisymm le lower
  exact ok

end JsProof.Test262.ClassicForCells
