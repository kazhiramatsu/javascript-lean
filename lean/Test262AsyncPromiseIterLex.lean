import Test262AsyncPromiseIterSyntax
import Test262RuntimeLex
import Test262Source

/-!
The common strict lexer handles comments and quoted strings. In code position
only three complete diagnostic templates are recognized. Their sole hole
reads error.message. Its local binding must be checked at the use site.
The marker contains backticks and cannot be an IdentifierName.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

private def diagnostic (cs : List Char) : Option (List Char) :=
  Negative.Header.takeText "The promise should be rejected, but threw an exception: ${error.message}`" cs <|>
  Negative.Header.takeText "The promise should be resolved, but threw an exception: ${error.message}`" cs <|>
  Negative.Header.takeText "The promise should be resolved, but was rejected with error: ${error.message}`" cs

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  if c == '`' then
    return (.symbol (.word "`error.message`"),← diagnostic cs)
  let (part,tail) ← Runtime.Lex.read false line c cs
  if let .symbol (.number _) := part then guard (tail.head? != some '.')
  return (part,tail)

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
  | none => reject "syntax" "unsupported combinator token"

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

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _ :: _,[] => none
  | x :: xs,t :: ts => if x = t.lexeme then take xs ts else none

def sameLine (ts : Tokens) : Bool := ts.head?.any (fun t => !t.line)

-- The two fixed descriptor keys in this grammar are ASCII.
def asciiKey (name : String) : Lexeme := .str ((bytes name).map Char.toNat)

def noBreak (ts : Tokens) : Option Tokens :=
  if sameLine ts then some ts else none

def number : Reader Nat
  | ⟨.number n,_⟩ :: ts => some (n,ts)
  | _ => none

def quoted : Reader Text
  | ⟨.str s,_⟩ :: ts => some (s,ts)
  | _ => none

def literal : Reader Scalar
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.number n,_⟩ :: ts => some (.natural n,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ts => do return (.symbol,← take [.word "Symbol",.lp,.rp] ts)

def operation : Reader Op
  | ⟨.word "all",_⟩ :: ts => some (.all,ts)
  | ⟨.word "allSettled",_⟩ :: ts => some (.allSettled,ts)
  | ⟨.word "any",_⟩ :: ts => some (.any,ts)
  | ⟨.word "race",_⟩ :: ts => some (.race,ts)
  | _ => none

def iteratorKey : List Lexeme := [.word "Symbol",.dot,.word "iterator"]

def errorValue (ts : Tokens) := take [.word "new",.word "Test262Error",.lp,.rp] ts

end JsProof.Test262.AsyncPromiseIter
