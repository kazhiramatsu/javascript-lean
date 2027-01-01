import JPreservationPostResult
import JPreservationBridgeFragments

/-!
The shared do-while(false) grammar admits any leading expression list
and body prefix, both transfers, selected and unselected if arms, and
an unvisited suffix. Only literal statements may be used in the lists.
All inner semicolons are explicit. The final semicolon is optional.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}

inductive Jump where
  | stop
  | more

def Jump.kind : Jump → Exit
  | .stop => .stop none
  | .more => .next none

def Jump.keyword : Jump → String
  | .stop => "break"
  | .more => "continue"

def Jump.term : Jump → T
  | .stop => exit
  | .more => Loop.againStmt

def Jump.branch (j : Jump) (a : Arm) := Sequence.block (terms a ++ [j.term])
def Jump.body (j : Jump) (a : Arm) := Statement.block (values a ++ [.jump j.kind])
def Jump.source (j : Jump) (a : Arm) : List Lexeme :=
  [.lc] ++ words a ++ [.word j.keyword,.semi,.rc]

inductive Choice where
  | positive (other : Option Arm)
  | negative (other : Arm)

def Choice.test : Choice → Bool
  | .positive _ => true
  | .negative _ => false

def Choice.term (body : T) : Choice → T
  | .positive other => Branch.branch (Branch.literal true).val body (optional other)
  | .negative other => Branch.branch (Branch.literal false).val (block other) (present body)

def Choice.statement (body : Statement) : Choice → Statement
  | .positive other => .choose (.literal (.bool true)) body ((other.map statements).getD .blank)
  | .negative other => .choose (.literal (.bool false)) (statements other) body

def Choice.source (body : List Lexeme) : Choice → List Lexeme
  | .positive other => [.word "if",.lp,.word "true",.rp] ++ body ++
      (match other with | none => [] | some c => .word "else" :: braces c)
  | .negative other =>
      [.word "if",.lp,.word "false",.rp] ++ braces other ++ [.word "else"] ++ body

inductive Transfer where
  | direct (j : Jump)
  | conditional (side : Choice) (a : Arm) (j : Jump)

def Transfer.jump : Transfer → Jump
  | .direct j | .conditional _ _ j => j

def Transfer.term : Transfer → T
  | .direct j => j.term
  | .conditional side a j => side.term (j.branch a)

def Transfer.statement : Transfer → Statement
  | .direct j => .jump j.kind
  | .conditional side a j => side.statement (j.body a)

def Transfer.source : Transfer → List Lexeme
  | .direct j => [.word j.keyword,.semi]
  | .conditional side a j => side.source (j.source a)

def Transfer.old : Transfer → Option Scalar
  | .direct _ => none
  | .conditional _ a _ => output a

def Transfer.modern : Transfer → Option Scalar
  | .direct _ => none
  | .conditional _ a _ => some ((output a).getD .undef)

def Transfer.events : Transfer → List Event
  | .direct _ => []
  | .conditional side _ _ => [.choose side.test]

inductive Body where
  | normal (xs : Arm)
  | interrupt (before : Arm) (jump : Transfer) (after : Arm)

def Body.items : Body → List Statement
  | .normal xs => values xs
  | .interrupt a j b => (values a ++ [j.statement]) ++ values b

def Body.term : Body → T
  | .normal xs => block xs
  | .interrupt a j b => Sequence.block ((terms a ++ [j.term]) ++ terms b)

def Body.source : Body → List Lexeme
  | .normal xs => braces xs
  | .interrupt a j b => [.lc] ++ words a ++ j.source ++ words b ++ [.rc]

def Body.kind : Body → Exit
  | .normal _ => .normal
  | .interrupt _ j _ => j.jump.kind

def Body.old : Body → Option Scalar
  | .normal xs => output xs
  | .interrupt a j _ => j.old.or (output a)

def Body.modern : Body → Option Scalar
  | .normal xs => output xs
  | .interrupt a j _ => j.modern.or (output a)

def Body.events : Body → List Event
  | .normal _ => []
  | .interrupt _ j _ => j.events

def Body.done (b : Body) := b.events ++ (if b.kind = .stop none then [] else [.test false])

def Body.loop (b : Body) (labs : T) := PostLoop.loop labs (Branch.literal false).val b.term

structure Trial where
  prior : Arm
  body : Body

def Trial.source (p : Trial) : List Lexeme :=
  words p.prior ++ [.word "do"] ++ p.body.source ++ [.word "while",.lp,.word "false",.rp]

def Trial.items (p : Trial) : List Statement :=
  values p.prior ++ [.once [] (.block p.body.items)]

def Trial.flow (p : Trial) : Completions.Flow.Script := ⟨[],.none,.block p.items⟩
def Trial.program (p : Trial) (strict : Bool) :=
  Series.top strict (terms p.prior ++ [p.body.loop nilV])
def Trial.old (p : Trial) := p.body.old.or (output p.prior)
def Trial.modern (p : Trial) := p.body.modern.getD .undef
def Trial.after (p : Trial) (s : Completions.State) :=
  {s with log := s.log ++ p.body.done}

def Trial.agrees (p : Trial) := decide ((p.old.getD .undef).datum = p.modern.datum)

def Shared (strict : Bool) (src : Values.Text) (p : Trial) :=
  ∃ ts, Completions.nested src = some ts ∧
    (ts.map Runtime.Token.lexeme = p.source ∨ ts.map Runtime.Token.lexeme = p.source ++ [.semi]) ∧
    Completions.Flow.read false strict ts = some p.flow

theorem Shared.unique {strict src p q} (a : Shared strict src p) (b : Shared strict src q) :
    p.flow = q.flow := by
  obtain ⟨xs,u,_,first⟩ := a
  obtain ⟨ys,v,_,second⟩ := b
  have same := Option.some.inj (u.symm.trans v)
  subst ys
  exact Option.some.inj (first.symm.trans second)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
