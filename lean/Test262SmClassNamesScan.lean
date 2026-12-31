import Test262SmMethodGrammar

/-!
One-line cooked Function parameters. Detect mismatched bracket, parenthesis and brace pairs. No slash, template delimiters or escape scanner can hide a delimiter across lines. Quoted strings remain atomic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Values (Text)
open JsProof.Test262.Runtime (Tokens Token Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded repack)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
namespace Dynamic

def allowed (u : Nat) := SmMethodGrammar.unit u ||
  [34,46,59,91,93].contains u

def scan (s : Text) : Option Tokens := do
  guard (s.all allowed)
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  Numeral.Scanner.Stream.scan SmMethodGrammar.bodyPiece (s.length+1) false cs

def Scanned (s : Text) (t : Tokens) :=
  s.all allowed = true ∧ (SmGeneratorSyntax.code s).map Char.toNat = s ∧
  Numeral.Scanner.Stream.Scanned SmMethodGrammar.bodyPiece false (SmGeneratorSyntax.code s) t

theorem scanned {s ts} (ok : scan s = some ts) : Scanned s ts := by
  obtain ⟨_,check,ok⟩ := unpack ok
  obtain ⟨_,eq,rest⟩ := unpack ok
  refine ⟨guarded check,?_,Numeral.Scanner.Stream.sound rest⟩
  by_cases h : (SmGeneratorSyntax.code s).map Char.toNat = s
  · exact h
  · rw [guard,ite_eq_right h] at eq;cases eq

inductive Need where
  | brace | paren | bracket
  deriving DecidableEq

def push (stack : List Need) : Lexeme → Option (List Need)
  | .lb => some (.bracket::stack)
  | .rb => match stack with | .bracket::rest => some rest | _ => none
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


end Dynamic

end JsProof.Test262.SmClassNames
