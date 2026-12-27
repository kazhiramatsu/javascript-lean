import Test262ModuleImportSpaceSyntax

/-!
Keep the namespace scanner's comparison and spread tags. Reserve a
separate tag for the callback arrow and reject its usual increment
spelling. Only Script goals admit HTML comments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open JsProof.Test262.Runtime
namespace Scan

-- A template has a literal ASCII prefix, a final key.toString()
-- substitution and no suffix. Expand it into the token sequence for
-- prefix + key.toString(). Only closeWith in a checked key loop
-- accepts this sequence and it checks the key's lexical binding.
def message : Input → Option (Lex.Part × Input)
  | [] => none
  | '$' :: '{' :: rest => do
    let name := rest.takeWhile idPart
    guard (name.head?.any idStart)
    let '.'::'t'::'o'::'S'::'t'::'r'::'i'::'n'::'g'::'('::')'::'}'::'`'::more :=
      rest.drop name.length | none
    return (.symbol (.str []),'+' :: (name ++ bytes ".toString()" ++ more))
  | c :: rest => do
    guard (c.toNat ≥ 32 && c.toNat < 127 && c != '`' && c != '\\')
    let (.symbol (.str units),more) ← message rest | none
    return (.symbol (.str (c.toNat :: units)),more)

def part (web line : Bool) (c : Char) (cs : Input) : Option (Lex.Part × Input) :=
  match c, cs with
  | '`',rest => message rest
  | '=', '>'::tail => some (.symbol .increment,tail)
  | '+', '+'::_ => none
  | '>', '='::tail => some (.symbol .arrow,tail)
  | '>', tail => some (.symbol .both,tail)
  | '<', '!'::'-'::'-'::_ => Lex.read web line c cs
  | '<', tail => some (.symbol .addEq,tail)
  | '.', '.'::'.'::tail => some (.symbol .same,tail)
  | '&', '&'::_ | '+', '='::_ | '=', '='::_ => none
  | _,_ => Lex.read web line c cs

def scan (web : Bool) : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c :: cs => do
    let (p,more) ← part web line c cs
    let ts ← scan web fuel p.after more
    return p.emit line ts

inductive Scanned (web : Bool) : Bool → Input → Tokens → Prop where
  | done : Scanned web line [] []
  | next {p : Lex.Part} : part web line c cs = some (p,more) →
      Scanned web p.after more ts → Scanned web line (c :: cs) (p.emit line ts)

theorem sound {web fuel line cs ts} (h : scan web fuel line cs = some ts) :
    Scanned web line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,more⟩,head,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨us,tail,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .next head (ih tail)

def tokenize (g : Goal) (body : String) : Option Tokens :=
  let data := bytes body
  scan g.annexB (data.length + 1) true data


end Scan

end JsProof.Test262.ModuleImportSpace
