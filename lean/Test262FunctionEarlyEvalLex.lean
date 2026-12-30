import Test262SmStrictFormalsRules
import Test262SmGeneratorSyntaxChunks
import Test262Source

/-! ASCII no-substitution templates retain their line feeds. The
embedded Script receives a second scan with line-terminator flags.
Only a contiguous ellipsis is exposed as the rest token. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)
open JsProof.Test262.Runtime.Lex (Part)
open Numeral.Scanner.Stream (scan Scanned)

def template : Input → Option (Input × Input)
  | [] => none
  | '`' :: rest => some ([],rest)
  | c :: cs => do
    if c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '\\' ∧ c ≠ '$') then
      let (xs,rest) ← template cs
      return (c::xs,rest)
    else none

theorem delimited (ok : template cs = some (xs,rest)) :
    cs = xs ++ '`' :: rest := by
  induction cs generalizing xs with
  | nil => cases ok
  | cons c cs ih =>
    rw [template.eq_def] at ok
    split at ok
    · cases ok
    · rename_i _ eq
      cases eq
      cases ok
      rfl
    · rename_i _ eq
      cases eq
      split at ok
      · obtain ⟨⟨ys,tail⟩,decoded,last⟩ := bind_some_iff.mp ok
        cases last
        rw [ih decoded]
        rfl
      · cases ok

def piece (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '\n',_ => some (.space true,cs)
  | '.', '.'::'.'::xs => some (.symbol (.word "#rest"),xs)
  | '`',_ => do
    let (raw,rest) ← template cs
    return (.symbol (.str (raw.map Char.toNat)),rest)
  | _,_ => Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def lex := SmScanner.lex scheme

def nested (s : Text) : Option Tokens :=
  let cs := s.map Char.ofNat
  if (s.all (· < 128) && decide (cs.map Char.toNat = s)) then
    scan piece (cs.length+1) false cs
  else none

def Inside (s : Text) (ts : Tokens) :=
  ∃ cs, List.map Char.toNat cs = s ∧ s.all (· < 128) = true ∧ Scanned piece false cs ts

theorem inside (ok : nested s = some ts) : Inside s ts := by
  unfold nested at ok
  dsimp only at ok
  split at ok
  next valid =>
    obtain ⟨ascii,recovered⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨_,of_decide_eq_true recovered,ascii,Numeral.Scanner.Stream.sound ok⟩
  next => cases ok

end JsProof.Test262.FunctionEarlyEval
