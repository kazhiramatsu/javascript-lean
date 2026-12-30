import Test262SmTargetLexicalDecode

/-!
GetNewTarget skips lexical records. For each admitted nested direct Script, the actual PerformEval operation returns the nearest function's newTarget or an arrow identity capturing that frame. A later caller cannot change the captured result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

structure Capture where
  frame : Frame
  depth : Nat
  outer : List (Option Frame)
  arrowId : Nat

def Capture.read (s : Capture) := getNewTarget (List.replicate s.depth none ++ some s.frame::s.outer)
def Capture.inside (s : Capture) := {s with depth := s.depth+1}

theorem captured (s : Capture) : s.read = some s.frame.value := CallTarget.lexical ..

theorem saved (s : Capture) (later : Frame) :
    s.inside.read = some s.frame.value ∧
    getNewTarget (some later::s.outer) = some later.value :=
  ⟨captured _,rfl⟩

def ResultKind.answer (s : Capture) : ResultKind → V
  | .value => s.frame.value
  | .closure => .object s.arrowId

abbrev Compute := Bool → Text → Capture → Option EvalResult.Completion

def execute (sub : Compute) (strict : Bool) (s : Capture) : Expr → Option EvalResult.Completion
  | .read => s.read.map EvalResult.Completion.normal
  | .immediate => s.inside.read.map EvalResult.Completion.normal
  | .closure => some (.normal (.object s.arrowId))
  | .nested code => sub strict code s

def engine (sub : Compute) : EvalResult.Engine Expr Capture where
  parse text := (decode text).map fun e => .body false e
  eval direct strict expr s := do
    guard direct
    pure (← execute sub strict s.inside expr,s)

def replay : Nat → Compute
  | 0 => fun _ _ _ => none
  | n+1 => fun strict text s =>
    (EvalResult.perform (engine (replay n)) true ⟨strict,true⟩
      (.primitive (.text text)) s).map Prod.fst

def Performed (n : Nat) (strict : Bool) (text : Text) (s : Capture) (v : V) :=
  EvalResult.Performs (engine (replay n)) true ⟨strict,true⟩
    (.primitive (.text text)) s (.normal v) s

theorem performs {n text v expr} {s : Capture} {strict : Bool}
    (body : Parsed text expr)
    (ran : execute (replay n) strict s.inside expr = some (.normal v)) :
    Performed n strict text s v ∧ replay (n+1) strict text s = some (.normal v) := by
  have p : (engine (replay n)).parse text = some (.body false expr) := by
    change (decode text).map _ = _
    rw [decode_iff.mpr body];rfl
  have ok : Performed n strict text s v := by
    refine EvalResult.Performs.complete (text:=text) (c:=.normal v) rfl rfl p ?_
    have mode : (EvalResult.Site.mk strict true).strict false = strict := by cases strict <;> rfl
    rw [mode]
    change (do pure (← execute (replay n) strict s.inside expr,s)) = some (.normal v,s)
    rw [ran];rfl
  refine ⟨ok,?_⟩
  exact congrArg (Option.map Prod.fst) (EvalResult.perform_iff.mpr ok)

theorem Route.effective {n text k} (route : Route n text k) (s : Capture) (strict : Bool) :
    replay n strict text s = some (.normal (k.answer s)) ∧
      ∃ depth, n = depth+1 ∧ Performed depth strict text s (k.answer s) := by
  have lift : ∀ {s : Capture}, ∀ {m code e out}, Parsed code e →
      execute (replay m) strict s.inside e = some (.normal out) →
      replay (m+1) strict code s = some (.normal out) ∧
        ∃ depth, m+1 = depth+1 ∧ Performed depth strict code s out := by
    intro s m code e out parsed ran
    have p := performs parsed ran
    exact ⟨p.2,m,rfl,p.1⟩
  induction route generalizing s with
  | value body => exact lift body (by rw [execute,captured];rfl)
  | immediate body => exact lift body (by rw [execute,captured];rfl)
  | closure body => exact lift body rfl
  | nested body _ ih => exact lift body (ih s.inside).1

theorem disabled (n : Nat) (strict : Bool) (input : Text) (s : Capture) :
    EvalResult.perform (engine (replay n)) false ⟨strict,true⟩ (.primitive (.text input)) s = none := rfl

end JsProof.Test262.SmTargetLexical
