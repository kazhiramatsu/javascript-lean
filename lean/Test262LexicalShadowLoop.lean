import Test262LexicalShadowCell
import Test262JumpLetCell
import Test262ClassicForCost

/-!
A lexical head wraps the classic loop, and a separate declarative environment enters and leaves around each body. Failed assertions stop the body before the copy and postfix operation. The global projection exposes only the counter declared with var.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalShadow
open ForOf.Lexical (Atom num)
open ClassicForCells (Cell)
open ClassicFor (Loop Execution)
open JumpLet (Frame)
open Values (Number)
open GeneratorMeta (key)

/-- In the const form i is an outer var. In the let form both x and i
are allocated by the lexical loop head. The body always shadows y. -/
structure Plan where
  fixed : Bool
  x : Lane
  y : Lane
  inside : Two
  outside : Two
  deriving Lean.ToExpr

structure State where
  x : Cell
  counter : Frame
  retired : Option Cell

def start (p : Plan) : State :=
  ⟨p.x.enter p.fixed,⟨⟨.tdz,[]⟩,0,0⟩,none⟩

def copy (p : Plan) (s : State) :=
  if p.fixed then s else {s with x := s.x.copy,counter := s.counter.copy}

def visit (p : Plan) (s : State) := {s with retired := some (p.y.enter p.fixed)}
def bump (s : State) := {s with counter := s.counter.bump 0}

def test (p : Plan) (s : State) :=
  compare (read s.x) (read (p.y.enter p.fixed)) p.inside

def runBody (p : Plan) (s : State) : ForOf.Exit × State :=
  (if test p s then .normal (some .undef) else .raised (.test none),visit p s)

def loop (p : Plan) : Loop State :=
  ⟨ClassicFor.skip,fun s => (.ok (),copy p s),
    fun s => (.ok (.primitive (.flag ((Number.ofNat s.counter.index).lt (.ofNat 1)))),s),
    runBody p,fun s => (.ok (),bump s)⟩

def entry (p : Plan) := copy p (start p)
def saved (p : Plan) := visit p (entry p)
def updated (p : Plan) := bump (copy p (saved p))

def global (p : Plan) (s : State) : Objects.Object :=
  if p.fixed then {properties := [(key "i",.data (num s.counter.index) true true false)]}
  else {}

theorem copy_rule (p : Plan) (s : State) :
    if p.fixed then copy p s = s else
      (copy p s).counter.cell.address ≠ s.counter.cell.address ∧
      (copy p s).counter.index = s.counter.index := by
  unfold copy
  cases p.fixed with
  | true => rfl
  | false => exact ⟨Ne.symm (JumpLet.copied s.counter).2.1,rfl⟩

theorem addresses (p : Plan) :
    if p.fixed then
      (entry p).x.address = (start p).x.address ∧
      (updated p).x.address = (entry p).x.address
    else
      (entry p).x.address ≠ (start p).x.address ∧
      (updated p).x.address ≠ (entry p).x.address := by
  obtain ⟨fixed,x,y,inside,outside⟩ := p
  cases fixed with
  | false => exact ⟨Ne.symm (ClassicForCells.fresh (c := x.enter false) rfl).1,
      Ne.symm (ClassicForCells.fresh (c := (x.enter false).copy) rfl).1⟩
  | true => exact ⟨rfl,rfl⟩

theorem counter_write (p : Plan) :
    (copy p (saved p)).counter.cell.write (num 1) = some (updated p).counter.cell ∧
    (global p (updated p)).own (key "i") =
      (if p.fixed then some (.data (num 1) true true false) else none) ∧
    (global p (updated p)).own (key "x") = none ∧
    (global p (updated p)).own (key "y") = none := by
  obtain ⟨fixed,x,y,inside,outside⟩ := p
  cases fixed <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem initial_test (p : Plan) :
    (loop p).test (entry p) = (.ok (.primitive (.flag true)),entry p) := by
  have index : (entry p).counter.index = 0 := by
    obtain ⟨fixed,x,y,inside,outside⟩ := p
    cases fixed <;> rfl
  unfold loop
  dsimp only
  rw [index,Number.natural_lt (by decide) (by decide)]
  rfl

theorem last_test (p : Plan) :
    (loop p).test (updated p) = (.ok (.primitive (.flag false)),updated p) := by
  have index : (updated p).counter.index = 1 := by
    obtain ⟨fixed,x,y,inside,outside⟩ := p
    cases fixed <;> rfl
  unfold loop
  dsimp only
  rw [index,Number.natural_lt (by decide) (by decide)]
  rfl

theorem completed {p : Plan} (ok : test p (entry p) = true) :
    Execution (loop p) [] 2 (start p) ⟨.test,.normal (some .undef),updated p⟩ := by
  refine ⟨_,.ready rfl rfl,.next (.loop (e := .normal (some .undef))
    (u := saved p) (w := copy p (saved p)) (initial_test p) rfl ?_ rfl rfl rfl)
    (.next (.no (last_test p) rfl) .done)⟩
  change runBody p (entry p) = _
  rw [runBody,ite_eq_left ok]
  rfl

theorem aborted {p : Plan} (bad : test p (entry p) = false) :
    Execution (loop p) [] 1 (start p) ⟨.body,.raised (.test none),saved p⟩ := by
  refine ⟨_,.ready rfl rfl,.next (.stop (e := .raised (.test none))
    (u := saved p) (initial_test p) rfl ?_ rfl) .done⟩
  change runBody p (entry p) = _
  rw [runBody,bad]
  rfl

end JsProof.Test262.LexicalShadow
