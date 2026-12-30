import Test262SmGeneratorSyntaxGoal
import Test262SmClassLoopHarness

/-!
Check the decoded argument of Function with a restricted scanner. It tracks parentheses and braces through the complete body. An unsupported code unit gives no prediction, including any possible line terminator or comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodGrammar
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

-- In the inner grammar the source is a single cooked ASCII line with no
-- slash, quotes, templates, escape or newline. The scanner never needs
-- a RegExp lexical goal, and ASI before a left brace cannot fire here.
def unit (u : Nat) : Bool :=
  (97 ≤ u && u ≤ 122) || (48 ≤ u && u ≤ 57) ||
    [32,40,41,42,44,58,61,62,64,123,125].contains u

def invalidToken := Lexeme.word "#@"

def bodyPiece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '@' then some (.symbol invalidToken,cs)
  else Runtime.Lex.read false line c cs

def scan (s : Text) : Option Tokens := do
  guard (s.all unit)
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  Numeral.Scanner.Stream.scan bodyPiece (s.length+1) false cs

def Scanned (s : Text) (t : Tokens) :=
  s.all unit = true ∧ (SmGeneratorSyntax.code s).map Char.toNat = s ∧
  Numeral.Scanner.Stream.Scanned bodyPiece false (SmGeneratorSyntax.code s) t

theorem scanned {s ts} (ok : scan s = some ts) : Scanned s ts := by
  obtain ⟨_,allowed,ok⟩ := unpack ok
  obtain ⟨_,same,rest⟩ := unpack ok
  refine ⟨guarded allowed,?_,Numeral.Scanner.Stream.sound rest⟩
  by_cases eq : (SmGeneratorSyntax.code s).map Char.toNat = s
  · exact eq
  · rw [guard,ite_eq_right eq] at same; cases same

inductive Need where
  | brace | paren
  deriving DecidableEq

def push (stack : List Need) : Lexeme → Option (List Need)
  | .lc => some (.brace::stack)
  | .lp => some (.paren::stack)
  | .rc => match stack with | .brace::rest => some rest | _ => none
  | .rp => match stack with | .paren::rest => some rest | _ => none
  | _ => some stack

def nest : List Need → Tokens → Option (List Need)
  | stack,[] => some stack
  | stack,t::ts => do nest (← push stack t.lexeme) ts

inductive Matched : List Need → Tokens → List Need → Prop
  | done : Matched needs [] needs
  | step : push needs t.lexeme = some updated → Matched updated ts last →
      Matched needs (t::ts) last

theorem nest_iff {stack ts last} : nest stack ts = some last ↔ Matched stack ts last := by
  constructor
  · induction ts generalizing stack with
    | nil => intro ok; cases ok; exact .done
    | cons _ _ ih =>
      intro ok
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .step hit (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | step hit _ ih => exact repack hit ih

end JsProof.Test262.SmMethodGrammar
