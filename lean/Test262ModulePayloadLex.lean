import Test262ModulePayloadBytes
import Test262ModuleSourceBindingRead
import Test262ModuleAsyncLex
import Test262LiveTerms

/-!
The ordinary Module lexer is extended only at a number boundary. In
particular a prefix in a comment or in a string is never rewritten.
Hexadecimal numeric literals in byte assertions have one or two digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModulePayload.Read
open JsProof.Test262.Runtime (Tokens)

def hexadecimal : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs => do
    let hi ← NumericText.digit 16 c.toNat
    if let d :: ds := cs then
      if let some lo := NumericText.digit 16 d.toNat then
        guard (!ds.head?.any idPart)
        return (16 * hi + lo,ds)
    guard (!cs.head?.any idPart)
    return (hi,cs)

def extra (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '0','x' :: rest | '0','X' :: rest => do
    let (n,more) ← hexadecimal rest
    return (.symbol (.number n),more)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (p,tail) ← extra line c cs
    let rest ← scan n p.after tail
    return p.emit line rest

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next : extra line c cs = some (p,more) → Scanned p.after more ts →
      Scanned line (c :: cs) (p.emit line ts)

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
      cases step : extra line c cs with
      | none => simp [scan,step] at h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,step,tail] at h
        | some xs =>
          simp [scan,step,tail] at h
          subst ts
          exact .next step (ih tail)

end JsProof.Test262.ModulePayload.Read
