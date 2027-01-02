import JFlowActionFinish

/-!
A condition can update locals before selecting an arm. Both the
nested statement and the terminal case see those writes. A terminal
arm carries its suffix only if it can complete normally.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

variable {whole : Bool} {ss : List Stmt} {first second : Stmt} {name : String}
  {w : Bool} {k : B → Action Unit}

def arm (yes : Pieces.Piece m keys rights first)
    (no : Pieces.Piece m keys rights second) (v : Val) :
    Pieces.Checked m keys rights true (if Flow.truth v then exec m first else exec m second) := by
  cases Flow.truth v
  · exact no
  · exact yes

def choice (test : Predicate m keys rights e)
    (yes : Pieces.Piece m keys rights first) (no : Pieces.Piece m keys rights second) :
    Pieces.Piece m keys rights (.branch e first second) := by
  apply convert (test.continueWith (fun v => if Flow.truth v then exec m first else exec m second)
    (arm yes no))
  intro sys s t out
  rw [exec]

def armWithTail (yes : Pieces.Body m keys rights (first :: ss))
    (no : Pieces.Body m keys rights (second :: ss)) (selected : Bool) :
    Pieces.Checked m keys rights false (Act.bind
      (if selected then exec m first else exec m second) (fun _ => execList m ss)) := by
  cases selected
  · exact convert no (by intro sys s t out;rw [execList];rfl)
  · exact convert yes (by intro sys s t out;rw [execList];rfl)

def chooseTail (test : Predicate m keys rights e)
    (yes : Pieces.Body m keys rights (first :: ss)) (no : Pieces.Body m keys rights (second :: ss)) :
    Pieces.Body m keys rights (.branch e first second :: ss) := by
  apply convert (test.continueWith (fun v => Act.bind
    (if Flow.truth v then exec m first else exec m second) (fun _ => execList m ss))
    (fun v => armWithTail yes no (Flow.truth v)))
  intro sys s t out
  rw [execList,exec,Modify.assoc]

def branch (test : Predicate m keys rights e)
    (yes : Blocks.Program m keys (first :: ss) rights)
    (no : Blocks.Program m keys (second :: ss) rights) :
    Blocks.Program m keys (.branch e first second :: ss) rights := by
  let evalBranch := fun f =>
    let next := Journal.applyTo f (test.compute f).log
    Branches.pick (test.compute f).result (yes.compute next) (no.compute next)
  apply program (chooseTail test (terminal yes) (terminal no)) evalBranch
  intro f
  change progress (test.compute f) f
    (fun v => (armWithTail (terminal yes) (terminal no) (Flow.truth v)).compute) = .error (evalBranch f)
  unfold evalBranch progress Branches.pick
  cases h : (test.compute f).result with
  | error => rfl
  | ok v =>
    dsimp only
    cases Flow.truth v <;> rfl

theorem branch_iff (arg : Predicate m keys rights e) (scope : Scope m s keys f rights)
    (gate : arg.needs cs s.heap f) {v : Val} (hit : (arg.compute f).result = .ok v)
    {out : Flow.Exit Unit} :
    Runs (guarded m cs) (exec m (.branch e first second)) s out t ↔
    Runs (guarded m cs) (if Flow.truth v then exec m first else exec m second)
      (Journal.run s (arg.compute f).log) out t := by
  have ran := arg.runs gate scope
  rw [Record.exit,hit] at ran
  rw [exec,Application.next_iff ran]
  rfl

end JsProof.JSCert.FlowBridge.Effects
