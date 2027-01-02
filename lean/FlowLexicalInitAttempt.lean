import FlowLexicalInitExpression
import Test262LexicalInitAttempt

/-!
Reserve a cell before the first statement or initializer. A failed
expression bypasses initialization. The assertion validates the error
kind and retains the store at the catch point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}

open LexicalInit (Expression Closure plusOne Body)
variable {e : Expression} {f : Closure} {fixed : Bool}
open LexicalInit (initialValue env ErrorKind)
variable {p : LexicalInit.Program} {fault : Fault}


def finish (i : Site) (explicit : Option V) : LexicalInit.Exit → Code Store LexicalInit.Exit
  | .error fault => .done (.error fault)
  | .ok val => (install i (explicit.getD val)).bind fun _ => .done (.ok .undef)

theorem finish_eq (i : Site) (explicit : Option V) (r : LexicalInit.Exit) (s : Store) :
    effect (finish i explicit r) s = LexicalInit.finishDirect i explicit (r,s) := by
  cases r with
  | error => rfl
  | ok val =>
    rw [finish,sequence,store_effect,install_eq]
    dsimp only [LexicalInit.finishDirect,LexicalInit.declareAfter]
    cases LexicalInit.install i (explicit.getD val) s <;> rfl

def direct (i : Site) (strict : Bool) (chain : Chain) (e : Expression) (explicit : Option V) :=
  (evaluate strict chain e).bind (finish i explicit)

theorem direct_eq (i : Site) (strict : Bool) (chain : Chain) (e : Expression)
    (explicit : Option V) (s : Store) :
    effect (direct i strict chain e explicit) s =
      (LexicalInit.evaluate strict chain e s >>= LexicalInit.finishDirect i explicit) := by
  rw [direct,sequence,evaluate_eq]
  apply continue_eq
  rintro ⟨r,t⟩; exact finish_eq i explicit r t

def attempt (p : LexicalInit.Program) (strict : Bool) (i : Site) (parent : Chain) :
    Code Store LexicalInit.Exit :=
  (reserve i p.fixed).bind fun _ =>
    let chain := env p i parent
    match p.use with
    | .prior => direct i strict chain .identifier (some (initialValue p.fixed))
    | .initializer => direct i strict chain .plus none
    | .closure body => call ⟨chain,strict,body⟩

theorem attempt_eq (p : LexicalInit.Program) (strict : Bool) (i : Site)
    (parent : Chain) (s : Store) :
    effect (attempt p strict i parent) s = LexicalInit.attempt p strict i parent s := by
  rw [attempt,sequence,store_effect,reserve,modify_eq,LexicalInit.attempt]
  dsimp only [Option.map,Bind.bind,Option.bind]
  cases p.use with
  | prior | initializer => exact direct_eq _ _ _ _ _ _
  | closure => exact call_eq _ _

theorem blocked (p : LexicalInit.Program) (strict : Bool) (i : Site)
    (parent : Chain) (s : Store) :
    Trace (attempt p strict i parent) s (.error (.temporal i)) (LexicalInit.reserve i p.fixed s) := by
  rw [Trace,trace_iff,attempt_eq]
  exact LexicalInit.attempted ..

def expect (wanted : ErrorKind) (body : Code Store LexicalInit.Exit) : Code Store Fault :=
  body.bind fun r =>
    match r with
    | .ok _ => .blocked "expected throw"
    | .error f => insist (decide (f.kind = wanted)) (.done f)

theorem expect_eq (wanted : ErrorKind) (body : Code Store LexicalInit.Exit) (s : Store) :
    effect (expect wanted body) s = LexicalInit.throws wanted (effect body s) := by
  rw [expect,sequence,LexicalInit.throws]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | ok => rfl
  | error fault => cases wanted <;> cases fault <;> rfl

theorem expect_iff {wanted : ErrorKind} {body : Code Store LexicalInit.Exit} :
    Trace (expect wanted body) s fault t ↔
      Trace body s (.error fault) t ∧ fault.kind = wanted := by
  rw [Trace,trace_iff,expect_eq,LexicalInit.throws_iff,Trace,trace_iff]

end JsProof.Test262.LexicalInitComposition
