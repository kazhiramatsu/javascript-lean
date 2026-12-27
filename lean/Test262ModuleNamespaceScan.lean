import Test262ModuleNamespaceSyntax

/-!
Module source scanner with comparison operators and Greek lowercase letter aliases.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime
namespace Scan

-- The namespace extensions use four token tags unavailable in the
-- admitted core grammar. Reject the old spellings in this scanner so
-- a malformed operator cannot be accepted by reusing a tag.
def name (c : Char) (cs : Input) : Option (Lex.Part × Input) := do
  let ([u],k) ← Values.Text.chunk c cs | none
  guard (0x3b1 ≤ u && u ≤ 0x3c9)
  return (.symbol (.word (String.singleton (Char.ofNat u))),cs.drop k)

def part (line : Bool) (c : Char) (cs : Input) : Option (Lex.Part × Input) :=
  match c, cs with
  | '>', '='::tail => some (.symbol .arrow,tail)
  | '>', tail => some (.symbol .both,tail)
  | '<', tail => some (.symbol .addEq,tail)
  | '.', '.'::'.'::tail => some (.symbol .same,tail)
  | '=', '>'::_ | '&', '&'::_ | '+', '='::_ | '=', '='::_ => none
  | '\\', 'u'::_ => name c cs
  | _,_ => if c.toNat == 206 || c.toNat == 207 then name c cs else Lex.read false line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c :: cs => do
    let (p,more) ← part line c cs
    let ts ← scan fuel p.after more
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Lex.Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases head : part line c cs with
      | none => simp [scan,head] at h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,head,tail] at h
        | some us =>
          simp [scan,head,tail] at h
          subst ts
          exact .next head (ih tail)


def tokenize (body : String) : Option Tokens :=
  let data := bytes body
  scan (data.length + 1) true data

end Scan

end JsProof.Test262.ModuleNamespace
