import Test262FunctionRestNamesInvoke
import Test262SmGeneratorSyntaxChunks

/-! A template token is recognized only as one exact raw template, including both occurrences of the single identifier. Eval receives the fragments with the same string substituted twice. The inserted strings cannot contain punctuation, escapes or line breaks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def bake (k : Form) (x : String) : String :=
  match k with
  | .arrow => "var q = (..." ++ x ++ ") => " ++ x ++ " + 42;"
  | .ordinary => "function r(x, ..." ++ x ++ ") { return x + " ++ x ++ "; }"

def template (k : Form) := bake k "${badName}"

def cut : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | x::xs,c::cs => if x = c then cut xs cs else none
  | _,_ => none

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '\n' then some (.space true,cs) else
  if c.toNat = 96 then
    if let some rs := cut (bytes (template .arrow ++ "`")) cs then
      some (.symbol (.word "#arrowTemplate"),rs)
    else if let some rs := cut (bytes (template .ordinary ++ "`")) cs then
      some (.symbol (.word "#declTemplate"),rs)
    else none
  else if c = '.' then
    match cs with
    | '.'::'.'::rs => some (.symbol (.word "..."),rs)
    | _ => Runtime.Lex.read false line c cs
  else Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (src : String) : JsProof.Result Tokens :=
  if plain src then SmScanner.lex scheme src else JsProof.reject "rest" "escape in source"

def syntaxOf (k : Form) (n : Name) : List Lexeme :=
  match k with
  | .arrow => [.word "var",.word "q",.eq,.lp,.word "...",.word n.text,.rp,.arrow,
      .word n.text,.plus,.number 42,.semi]
  | .ordinary => [.word "function",.word "r",.lp,.word "x",.comma,.word "...",.word n.text,.rp,
      .lc,.word "return",.word "x",.plus,.word n.text,.semi,.rc]

def exactTokens (k : Form) (n : Name) : Tokens := (syntaxOf k n).map fun x => ⟨x,false⟩

theorem fixed_spelling (k : Form) (n : Name) :
    lexAll (bake k n.text) = .ok (exactTokens k n) := by
  cases k <;> cases n <;> rfl'

end JsProof.Test262.FunctionRestNames
