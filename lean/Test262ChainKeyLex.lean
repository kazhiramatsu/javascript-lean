import Test262ChainFlow
import TestNegativeNames

/-!
Escaped IdentifierName uses the existing maximal ASCII decoder. Keep the optional operator separate from numeric literals and preserve comments around division.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainKey
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (State World fetch put fresh record initial keyOf data writeNew Ops Link run Runs run_iff)


namespace Scanner
open Runtime.Lex (Part)

def other (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '/','/'::_ | '/','*'::_ => Optional.piece line c cs
  | '/','='::_ => none
  | '/',_ => some (.symbol (.word "/"),cs)
  | _,_ => Optional.piece line c cs

/-- Unicode escapes are decoded only in the IdentifierName position
immediately following an optional access token. Elsewhere the ordinary
Runtime lexer rejects unquoted backslashes. -/
def piece (line property : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) := do
  if property && (idStart c || c == '\\') then
    let (x,t) ← Negative.Names.readName c cs
    pure (.symbol (.word x.text),t.rest)
  else other line c cs

def follows (property : Bool) : Part → Bool
  | .space _ => property
  | .symbol (.word "?.") => true
  | _ => false

def scan : Nat → Bool → Bool → List Char → Option Tokens
  | 0,_,_,_ => none
  | _+1,_,_,[] => some []
  | n+1,line,property,c::cs => do
    let (p,t) ← piece line property c cs
    let rest ← scan n p.after (follows property p) t
    pure (p.emit line rest)

theorem decoded {line c cs x t}
    (started : (idStart c || c == '\\') = true)
    (ok : Negative.Names.readName c cs = some (x,t)) :
    piece line true c cs = some (.symbol (.word x.text),t.rest) := by
  rw [piece,started,ok]
  rfl

theorem same_field {line c d cs ds x y t u}
    (a : (idStart c || c == '\\') = true)
    (b : (idStart d || d == '\\') = true)
    (hx : Negative.Names.readName c cs = some (x,t))
    (hy : Negative.Names.readName d ds = some (y,u))
    (name : x.text = y.text) :
    (piece line true c cs).map Prod.fst = (piece line true d ds).map Prod.fst := by
  rw [decoded a hx,decoded b hy,name]
  rfl

end Scanner

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Scanner.scan (cs.length+1) false false cs with
  | some ts => .ok ts
  | none => JsProof.reject "optional" "unsupported keyed optional access token"

end JsProof.Test262.ChainKey
