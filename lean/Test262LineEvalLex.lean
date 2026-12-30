import Test262DirectiveRead

/-!
The same byte scanner serves the outer Script and the decoded eval input. U+180E can occur inside a line comment without terminating it. Outside comments it is never accepted as whitespace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineEval
open JsProof.Values (Text Number)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number)
open TopLevel (Env varProperty)
open JsProof.Objects.Assign (bind_some_iff)

/-- Comments and quotes are read atomically. Never form a shift token
from separated characters. The injected names cannot be identifiers. -/
def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '/', '/'::_ | '/', '*'::_ => WhiteLex.part line c cs
  | '/', '='::_ | '%', '='::_ | '<', '='::_ => none
  | '/',_ => some (.symbol (.word "op:/"),cs)
  | '%',_ => some (.symbol (.word "op:%"),cs)
  | '<','<'::'='::_ | '>','>'::'='::_ | '>','>'::'>'::_ => none
  | '<','<'::t => some (.symbol (.word "op:<<"),t)
  | '>','>'::t => some (.symbol (.word "op:>>"),t)
  | '<',_ => some (.symbol (.word "op:<"),cs)
  | _,_ => WhiteLex.part line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,t) ← part line c cs
    return WhiteLex.emit line c cs p (← scan fuel p.after t)

inductive Scanned : Bool → Input → Tokens → Prop
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} : part line c cs = some (p,tail) →
      Scanned p.after tail ts → Scanned line (c::cs) (WhiteLex.emit line c cs p ts)

theorem sound {fuel} (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ f ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,step,ok⟩ := bind_some_iff.mp ok
      obtain ⟨rest,tail,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .next step (ih tail)

theorem Scanned.deterministic (a : Scanned line cs ts) (b : Scanned line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b;rfl
  | next step _ ih =>
    cases b with
    | next other tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans other))
      rw [ih tail]

def tokenize (cs : Input) := scan (cs.length+1) false cs

def lex (s : String) : JsProof.Result Tokens :=
  match tokenize (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "line-eval" "unsupported line or operator token"

theorem scanned {text ts} (ok : lex text = .ok ts) : Scanned false (bytes text) ts := by
  unfold lex at ok
  cases run : tokenize (bytes text) with
  | none => rw [run] at ok; cases ok
  | some _ => rw [run] at ok; cases ok; exact sound run

def nested (s : Text) : Option Tokens :=
  if s.all WhiteLex.bmp then tokenize (s.flatMap LiteralSpace.utf8) else none

theorem inside (ok : nested s = some ts) :
    s.all WhiteLex.bmp = true ∧ Scanned false (s.flatMap LiteralSpace.utf8) ts := by
  unfold nested at ok
  split at ok
  next yes => exact ⟨yes,sound ok⟩
  next => cases ok

end JsProof.Test262.LineEval
