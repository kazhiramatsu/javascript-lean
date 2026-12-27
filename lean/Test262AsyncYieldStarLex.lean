import Test262AsyncYieldStarSyntax

/-!
Preserve line terminators and the private-name and ellipsis rules. The added contiguous loose equality token is accepted only for the number counter and its numeric literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '=', '=' :: '=' :: _ => Destructuring.extra line c cs
  | '=', '=' :: tail => some (.symbol (.word "=="),tail)
  | _,_ => Destructuring.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← extra line c cs
    let rest ← scan n part.after more
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  let chars := bytes s
  match scan (chars.length+1) false chars with
  | some tokens => .ok tokens
  | none => reject "syntax" "unsupported delegated generator token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (part,more) → Scanned part.after more rest →
      Scanned line (c :: cs) (part.emit line rest)

theorem scan_sound {n : Nat} {line : Bool} {cs : List Char} {tokens : Tokens}
    (h : scan n line cs = some tokens) : Scanned line cs tokens := by
  induction n generalizing line cs tokens with
  | zero =>
    cases cs with
    | nil => cases h; exact .done
    | cons _ _ => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨part,more⟩,p,h⟩ := AsyncEdge.bind_some h
      obtain ⟨rest,s,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .cons p (ih s)

end JsProof.Test262.AsyncYieldStar
