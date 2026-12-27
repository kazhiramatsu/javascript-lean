import Test262WriteSyntax
import Test262Identifier

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
Tokens keep the location of restricted productions. The only escape
extension here is an IdentifierName immediately followed by a colon in
the property-key position. Escaped keywords never start statements.
-/

abbrev Tokens := Destructuring.Tokens

def token (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  if digit c then
    match cs with
    | 'e' :: '0' :: rest | '.' :: '0' :: rest =>
      guard (!rest.head?.any idPart)
      return (.symbol (.number (c.toNat - 48)),rest)
    | _ => return ← Destructuring.extra line c cs
  match c,cs with
  | '!', '=' :: '=' :: rest => return (.symbol (.word "!=="),rest)
  | '*', '=' :: rest => return (.symbol (.word "*="),rest)
  | _, _ =>
    if idStart c || c == '\\' then
      let (x,escaped,rest) ← Identifier.read c cs
      if escaped then
        let ':' :: _ := rest | none
      return (.symbol (.word x),rest)
    Destructuring.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part,more) ← token line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported assignment token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : token line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {fuel line body ts} (h : scan fuel line body = some ts) :
    Scanned line body ts := by
  induction fuel generalizing line body ts with
  | zero =>
    cases body with
    | nil => cases h; exact .done
    | cons => cases h
  | succ fuel ih =>
    cases body with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : token line c cs with
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨part, more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan, step, next] at h
        | some rest =>
          simp [scan, step, next] at h
          subst ts
          exact .cons step (ih next)

end JsProof.Test262.Destructuring.Write
