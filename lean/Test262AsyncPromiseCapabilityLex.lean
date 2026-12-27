import Test262AsyncPromiseCapabilitySyntax

/-!
Full polarity, callback and receiver checks use the existing Promise lexer. One added punctuator is contiguous ellipsis for rest and spread. It cannot be an IdentifierName. Line-terminator checks apply to postfix updates, arrows, return and throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.', '.' :: '.' :: rest => some (.symbol (.word "..."),rest)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← extra line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported promise capability token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) → Scanned p.after more ts →
      Scanned line (c :: cs) (p.emit line ts)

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
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,step,tail] at h
        | some xs =>
          simp [scan,step,tail] at h
          subst ts
          exact .cons step (ih tail)


open PromiseMethod (take message sameLine)

def nextLineRestricted (xs : List Lexeme) (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take xs ts

def arrow (xs : List Lexeme) (ts : Tokens) :=
  nextLineRestricted (.arrow :: xs) ts

def host (ts : Tokens) :=
  take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

def diagnostic : Reader Text := fun ts => do
  let ⟨.str text,_⟩ :: ts ← take [.word "$DONE",.lp] ts | none
  return (text,← take [.rp,.semi] ts)

def failure : Reader Text := fun ts => do
  let ts ← take [.word "function",.lp,.rp,.lc] ts
  let (text,ts) ← diagnostic ts
  return (text,← take [.rc] ts)

def unlessBody : Reader Text := fun ts => do
  let (text,ts) ← diagnostic ts
  return (text,← take [.word "return",.semi,.rc] ts)

def success (ts : Tokens) := take [.word "$DONE",.lp,.rp,.semi,.rc] ts

def identity (formal name : String) : Reader Text := fun ts => do
  let ts ← take [.word "function",.lp,.word formal,.rp,.lc,.word "if",.lp,
    .word formal,.word "!==",.word name,.rp,.lc] ts
  let (message,ts) ← unlessBody ts
  return (message,← success ts)

def thenBlock (ts : Tokens) := take [.dot,.word "then",.lp] ts

def same (lhs : String) (ts : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word lhs,.comma] ts

def sameNumber (lhs : String) : Reader Nat := fun ts => do
  let ⟨.number n,_⟩ :: ts ← same lhs ts | none
  return (n,← message ts)

def useIntrinsic (ts : Tokens) :=
  take [.word "P",.dot,.word "resolve",.eq,.word "Promise",.dot,.word "resolve",.semi] ts

end JsProof.Test262.AsyncPromiseCapability
