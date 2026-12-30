import Test262IntlCatalogEntryRead

/-!
Add the two hexadecimal endpoints and the contiguous <= operator
required by the uppercase code loops. Inaccessible synthetic words
cannot be confused with identifiers in the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogDisplay
open Values Objects


open IntlNumeral.Read (Raw sourceToken)
abbrev Tokens := Runtime.Tokens
abbrev Group := Intl.Catalogue.Kind

inductive Program where
  | calendar | currency | collation | zone
  deriving Lean.ToExpr, Repr, DecidableEq

namespace Read
def symbol (line : Bool) (c : Char) (cs : Raw) : Option (Runtime.Lex.Part × Raw) :=
  match c,cs with
  | '<','='::t => some (.symbol (.word "<="),t)
  | '0','x'::'4'::'1'::t => if t.head?.any idPart then none else some (.symbol (.word "#0x41"),t)
  | '0','x'::'5'::'A'::t => if t.head?.any idPart then none else some (.symbol (.word "#0x5A"),t)
  | _,_ => sourceToken line c cs

def scan : Nat → Bool → Raw → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← symbol line c cs
    return p.emit line (← scan n p.after t)
end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale data query token"
end JsProof.Test262.IntlCatalogDisplay
