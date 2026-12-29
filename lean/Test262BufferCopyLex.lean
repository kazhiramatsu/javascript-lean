import Test262BufferCopyRun

/-!
The closed source grammar admits division in a numeric context and requires contiguous <=.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Test262.Runtime (Tokens Lexeme)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<','=' :: rest => some (.symbol (.word "<="),rest)
  | '/','=' :: _ => none
  | '/','/' :: _ | '/','*' :: _ => BufferBrand.extra line c cs
  | '/',rest => some (.symbol (.word "/"),rest)
  | _,_ => BufferBrand.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part, more) ← extra line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lex (body : String) : JsProof.Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => JsProof.reject "immutable-buffer-copy" "unsupported token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line body ts} (h : scan fuel line body = some ts) :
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
      cases step : extra line c cs with
      | none => simp [scan,step] at h
      | some pair =>
        obtain ⟨part,more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan,step,next] at h
        | some us =>
          simp [scan,step,next] at h
          subst ts
          exact .cons step (ih next)

theorem scanned {s ts} (ok : lex s = .ok ts) : Scanned false (bytes s) ts := by
  unfold lex at ok
  dsimp only at ok
  cases hit : scan ((bytes s).length+1) false (bytes s) with
  | none => rw [hit] at ok; cases ok
  | some r => rw [hit] at ok; cases ok; exact scan_sound hit

end JsProof.Test262.BufferCopy
