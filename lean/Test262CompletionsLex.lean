import Test262CompletionsScope
import Test262AsyncFromSyncSyntax
import Test262GeneratorMetaSyntax

/-!
The outer Script uses the ordinary Runtime scanner. Inner Scripts
are re-lexed from decoded UTF-16 values. Restrict to ASCII source units
and check exact round-tripping before scanning. Preserve comment line
breaks and recognize the two extra punctuators used in loop headers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open GeneratorMeta (unpack)
open Values (Text)

def lexAll := AsyncFromSync.lexAll
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

/-- These word payloads contain punctuation and cannot be emitted by
the ordinary identifier scanner. Both are accepted only by the loop
header parser and never by the binding grammar. -/
def less := Lexeme.word "<"
def subtract := Lexeme.word "-="

def readPart (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '-', '=' :: more => some (.symbol subtract,more)
  | '<', _ => some (.symbol less,cs)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← readPart line c cs
    let ts ← scan n p.after tail
    return p.emit line ts

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : readPart line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {n line cs ts} (ok : scan n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,tail⟩,head,ok⟩ := unpack ok
      obtain ⟨us,more,ok⟩ := unpack ok
      cases ok
      exact .next head (ih more)

theorem Scanned.unique {line cs ts us} (x : Scanned line cs ts) (y : Scanned line cs us) :
    ts = us := by
  induction x generalizing us with
  | done => cases y; rfl
  | next a _ ih =>
    cases y with
    | next b z =>
      cases Option.some.inj (a.symm.trans b)
      rw [ih z]

def nested (units : Text) : Option Tokens := do
  let cs := ScopeEval.Inner.code units
  guard (units.all (fun n => n < 128))
  guard (cs.map Char.toNat = units)
  scan (units.length+1) false cs

theorem decoded {units ts} (ok : nested units = some ts) :
    (ScopeEval.Inner.code units).map Char.toNat = units ∧
    Scanned false (ScopeEval.Inner.code units) ts := by
  unfold nested at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,exactText,ok⟩ := unpack ok
  exact ⟨ScopeEval.allowed exactText,scanned ok⟩

end JsProof.Test262.Completions
