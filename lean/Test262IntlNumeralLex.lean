import Test262PromiseMethodLex

/-!
Template bodies are represented by inaccessible punctuated
lexeme names. No escapes, quotes or newlines are skipped. All use
sites must match complete templates with known bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumeral
open Values


abbrev Tokens := Runtime.Tokens
namespace Read
abbrev Raw := List Char

def raw : Raw → Option (Raw × Raw)
  | [] => none
  | '`'::t => some ([],t)
  | x::xs => do
    guard (32 ≤ x.toNat ∧ x.toNat < 127 ∧ x ≠ '\\')
    let (s,t) ← raw xs
    return (x::s,t)

def template (s : String) := Runtime.Lexeme.word ("#template:" ++ s)

def sourceToken (line : Bool) (c : Char) (cs : Raw) :
    Option (Runtime.Lex.Part × Raw) :=
  match c with
  | '`' => do
    let (s,t) ← raw cs
    return (.symbol (template (String.ofList s)),t)
  | _ => PromiseMethod.extra line c cs

def scan : Nat → Bool → Raw → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← sourceToken line c cs
    return p.emit line (← scan n p.after t)

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported numbering-system token"

namespace Read
open PromiseMethod (Reader)
abbrev Words := List Runtime.Lexeme

def text : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def comma : Tokens → Tokens
  | ⟨.comma,_⟩::t => t
  | t => t

def rows {α : Type} (read : Reader α) : Nat → Reader (List α)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← read ts
    match t with
    | ⟨.rb,_⟩::u => return ([x],u)
    | ⟨.comma,_⟩::u =>
      let (xs,v) ← rows read n u
      return (x::xs,v)
    | _ => none

end Read
end JsProof.Test262.IntlNumeral
