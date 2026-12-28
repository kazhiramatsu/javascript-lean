import Test262FunctionReturnFactory
import Test262FunctionReturnEscape
import Test262FunctionReturnGlobals
import Test262FunctionReturnOverride
import Test262FunctionReturnCapture

/-!
A source-directed measurement of all guards and the resulting id field. In the noStrict example the final id adds an observable postcondition to the Script's own no-exception test. The dynamic body does not inherit strictness from the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

inductive Mode | both | sloppy
  deriving DecidableEq, Lean.ToExpr

def Mode.includes : Mode → Bool → Bool
  | .both,_ => true
  | .sloppy,s => !s

inductive Program
  | fields (form : Form) (t : Globals.Input)
  | primitive (form : Form) (x y : Text) (d : Values.Datum)
  | literal (form : Form) (x y : Text)
  | step (dynamic : Bool) (x y : Text) (expected : Nat)
  | append (x y suffix input expected : Text)
  | identity (nested : Bool) (s : Text)
  | assigned (n expected : Nat)
  | absent (n : Nat)
  | localCall (s expected : Text)
  | hidden (s : Text)
  | beforeEval (s : Text)
  | direct (s : Text)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .direct _ => .sloppy
  | _ => .both

abbrev val (x : Text) : V := .primitive (.text x)
def pairRead (p : V × V) := [p.1,p.2]

def execute (strict : Bool) : Program → Option (List V)
  | .fields _ t => Globals.observe strict t
  | .primitive _ x y d => (probe 1 (stop strict (val x) (val y) d) "foo" "bar").map pairRead
  | .literal _ x y => (probe 2 (replacement strict (val x) (val y)) "first" "second").map pairRead
  | .step dynamic x y _ => Escape.observe strict (if dynamic then .dynamic else .declaration)
      (val x) (val y) (num 1)
  | .append x y suffix s _ => Escape.observe strict (.expression suffix) (val x) (val y) (val s)
  | .identity nested s => do pure [← Capture.evaluate (setup "__FUNC" 0) strict nested [] (val s)]
  | .assigned n _ => do pure [← Factory.completed strict (.assigned n)]
  | .absent n => do pure [flag (← Factory.caught strict (.absent n))]
  | .localCall s _ => do pure [← Factory.completed strict (.localCall s)]
  | .hidden s => do pure [flag (← Factory.caught strict (.hidden s))]
  | .beforeEval s => do pure [flag (← Factory.caught strict (.beforeEval s))]
  | .direct s => do pure [← Factory.completed strict (.direct s)]

def Program.actual : Program → List V
  | .fields _ t => t.outputs
  | .primitive _ x .. => [val x,.undef]
  | .literal _ _ y => [.undef,val y]
  | .step _ _ y _ => [.undef,val y,num 2]
  | .append _ y suffix s _ => [.undef,val y,val (s ++ suffix)]
  | .identity _ s => [val s]
  | .assigned n _ => [num n]
  | .localCall s _ | .direct s => [val s]
  | .absent _ | .hidden _ | .beforeEval _ => [flag true]

def Program.required : Program → List V
  | .step _ _ y n => [.undef,val y,num n]
  | .append _ y _ _ expected => [.undef,val y,val expected]
  | .assigned _ expected => [num expected]
  | .localCall _ expected => [val expected]
  | .fields _ t => [.undef,num t.volume,.undef,num t.id,.undef,t.top.value]
  | .primitive _ x .. => [val x,.undef]
  | .literal _ _ y => [.undef,val y]
  | .identity _ s | .direct s => [val s]
  | .absent _ | .hidden _ | .beforeEval _ => [flag true]

theorem obtain_result (strict p) (allowed : (Program.mode p).includes strict = true) :
    execute strict p = some p.actual := by
  cases p with
  | fields _ t => exact Globals.result strict t
  | step dynamic x y _ =>
    cases dynamic
    · exact (Escape.increment strict (val x) (val y)).1
    · exact (Escape.increment strict (val x) (val y)).2
  | identity nested s => exact repack (Capture.identity strict nested [] (val s) (setup "__FUNC" 0)) rfl
  | direct _ => cases strict <;> first | rfl | cases allowed
  | _ => rfl

/-- No decimal re-rounding is needed at each source certificate.
The field reader requires the very same global references, and
Globals.result proves their equality for arbitrary literal inputs. -/
def check (p : Program) :=
  match p with
  | .fields .. => true
  | _ => decide (p.actual = p.required)

theorem normalized {p} : check p = true ↔ p.actual = p.required := by
  cases p with
  | fields _ _ => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | _ => exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem check_iff {strict p} (allowed : (Program.mode p).includes strict = true) :
    check p = true ↔ execute strict p = some p.required := by
  rw [obtain_result strict p allowed,Option.some.injEq]
  exact normalized

theorem mismatch {strict p} (allowed : (Program.mode p).includes strict = true)
    (fail : check p = false) : execute strict p ≠ some p.required := by
  intro success
  have ok := (check_iff allowed).mpr success
  rw [fail] at ok
  cases ok

theorem direct_excluded (s) :
    Program.mode (.direct s) = .sloppy ∧ execute true (.direct s) = none := ⟨rfl,rfl⟩

end JsProof.Test262.FunctionReturn
