import Test262BufferSlotsRead
import ObjectBufferAttempt

/-!
Only two extra numeric literal spellings are needed beyond the safe integer range.
The 1n marker cannot be a valid ordinary identifier. A token must end before a
permitted delimiter. The separate resize client also uses a distinct || token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferAttempt
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take options finish ascii)


def delimiter : List Char → Bool
  | [] => true
  | c :: _ => [')',',',' ','\n','\t','\r'].contains c

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  match c,cs with
  | '1','n'::rest =>
    guard (delimiter rest)
    return (.symbol (.word "1n"),rest)
  | '9','0'::'0'::'7'::'1'::'9'::'9'::'2'::'5'::'4'::'7'::'4'::'0'::'9'::'9'::'2'::rest =>
    guard (delimiter rest)
    return (.symbol (.number (2^53)),rest)
  | '|','|'::rest =>
    guard (!rest.head?.any (· == '='))
    return (.symbol (.word "||"),rest)
  | _,_ => Runtime.Lex.read false line c cs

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
  | none => JsProof.reject "buffer-attempt" "unsupported token"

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

end JsProof.Test262.BufferAttempt
