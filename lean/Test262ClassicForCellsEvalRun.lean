import Test262ClassicForCellsRun
import Test262ClassicForEmptyScope

/-!
Non-strict Script loops with direct eval. The surrounding var declarations create the global cells before the first closure. The true test enters the body, disabling the next test before the increment. In particular the final false test cannot run eval again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCellsEval
open ClassicFor (Execution Final Loop skip)
open ForOf (Exit Scalar)
open ForOf.Lexical (Closure globals load)
open ClassicForCells (Table Site lookup flag)

structure Triple where
  x : Scalar := .undef
  y : Scalar := .undef
  z : Scalar := .undef
  deriving Lean.ToExpr

inductive Plan where
  | head (x : Nat)
  | body (x y z : Nat)
  deriving Lean.ToExpr

inductive Event where
  | declareX | declareY | setZ | disable | capture (s : Site) (atCall : Triple)

structure State where
  vars : Triple := {}
  envs : Table := []
  live : Bool := true
  log : List Event := []
  aux : Option Closure := none

def global : Closure := ⟨globals,.returning⟩

def State.capture (s : State) (which : Site) : State :=
  {s with envs := (which,global) :: s.envs,log := s.log ++ [.capture which s.vars]}

def start := ({} : State).capture .before

/-- All three names are declared by the surrounding Script before any
eval is entered. The initialized global var cells remain writable. -/
def replace (old : Scalar) (n : Nat) : Scalar :=
  let site := ClassicForEmpty.evalVar false (.own false old)
  match (site.holding (.num n)).global with
  | .own _ v => v
  | .missing => old

theorem replaced (v : Scalar) (n : Nat) : replace v n = .num n := rfl

def State.evalX (s : State) (n : Nat) : State :=
  {s with vars := {s.vars with x := replace s.vars.x n}, log := s.log ++ [.declareX]}

def State.evalY (s : State) (n : Nat) : State :=
  {s with vars := {s.vars with y := replace s.vars.y n}, log := s.log ++ [.declareY]}

def State.stop (s : State) : State :=
  {s with live := false,log := s.log ++ [.disable]}

def init (p : Plan) (s : State) : State :=
  match p with
  | .head n => s.evalX n
  | .body .. => s

def test (p : Plan) (s : State) : Objects.Value × State :=
  if s.live then
    let next := match p with
      | .head .. => s
      | .body n _ _ => s.evalX n
    (.object 0,next.capture .test)
  else (flag false,s)

def body (p : Plan) (s : State) : Exit × State :=
  match p with
  | .head .. => (.normal (some (.bool false)),(s.capture .body).stop)
  | .body _ _ n =>
    let written := {s with vars := {s.vars with z := .num n},log := s.log ++ [Event.setZ]}
    let captured := written.capture .body
    (.normal none,{captured.stop with aux := ClassicForCells.lookup .body captured.envs})

def update (p : Plan) (s : State) : State :=
  match p with
  | .head .. => s.capture .update
  | .body _ y _ => (s.evalY y).capture .update

def loop (p : Plan) : Loop State :=
  ⟨fun s => (.ok (),init p s),skip,
    fun s => let (a,t) := test p s; (.ok a,t),
    body p,fun s => (.ok (),update p s)⟩

def result (p : Plan) : Final State :=
  let value := match p with
    | .head .. => Completions.Scalar.bool false
    | .body .. => Completions.Scalar.undef
  let first := (test p (init p start)).2
  let after := update p (body p first).2
  ⟨.test,.normal (some value),(test p after).2⟩

theorem run (p : Plan) : ClassicFor.run (loop p) [] 2 start = some (result p) := by
  cases p <;> rfl

theorem execution (p : Plan) : Execution (loop p) [] 2 start (result p) := by
  obtain ⟨n,le,ok⟩ := ClassicFor.run_iff.mp (run p)
  have miss : ClassicFor.run (loop p) [] 1 start = none := by cases p <;> rfl
  cases Nat.le_antisymm le ((ok.exact _).2.mp miss)
  exact ok

theorem head_trace (x : Nat) :
    let a : Triple := {x := .num x}
    let t := (result (.head x)).state
    t.log = [.capture .before {},.declareX,.capture .test a,.capture .body a,
      .disable,.capture .update a] ∧ t.aux = none := ⟨rfl,rfl⟩

theorem body_trace (x y z : Nat) :
    let a : Triple := {x := .num x}
    let b : Triple := {x := .num x,z := .num z}
    let c : Triple := ⟨.num x,.num y,.num z⟩
    let t := (result (.body x y z)).state
    t.log = [.capture .before {},.declareX,.capture .test a,.setZ,.capture .body b,
      .disable,.declareY,.capture .update c] ∧ t.aux = some global ∧
      t.aux = ClassicForCells.lookup .body t.envs := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ClassicForCellsEval
