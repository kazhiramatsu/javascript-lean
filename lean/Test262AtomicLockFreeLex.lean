import Test262AtomicLockFreeRun
import Test262AtomicViewsLex

/-!
All decimal digits participate in the exact binary64 input. The profile permits no numeric separators, trailing identifiers, exponents, or legacy octal forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

/-- The second component of this profile's decimal token is the number
of fractional places. Only the custom reader emits decimal tokens. -/
def fraction : Runtime.Input → Nat → Nat → Nat × Nat × Runtime.Input
  | [],c,p => (c,p,[])
  | ch::cs,c,p =>
    if digit ch then fraction cs (c*10+(ch.toNat-48)) (p+1) else (c,p,ch::cs)

def decimal (first : Char) (cs : Runtime.Input) : Option (Runtime.Lex.Part × Runtime.Input) := do
  guard (first != '0' || !cs.head?.any digit)
  let (whole,t) := AtomicViews.numeral 10 (first.toNat-48) cs
  let (symbol,t) ← match t with
    | '.'::rest => do
      let (c,p,endOfToken) := fraction rest whole 0
      guard (0 < p ∧ p ≤ 8 ∧ c < 10^20)
      pure (Lexeme.tenths c p,endOfToken)
    | _ => do
      guard (whole ≤ 9007199254740991)
      pure (.number whole,t)
  guard (!t.head?.any idPart)
  pure (.symbol symbol,t)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  if digit c then decimal c cs
  else if c = '<' then some (.symbol (.word "<"),cs)
  else Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported lock-free query token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

open AsyncFromSync (take textToken)

def noBreak : Tokens → Option Tokens
  | tok::ts => if tok.line then none else some (tok::ts)
  | _ => none

def number : Read Numeric := fun t => do
  let (neg,t) := match t with
    | ⟨.minus,_⟩::rest => (true,rest)
    | _ => (false,t)
  match t with
  | ⟨.number n,_⟩::rest => pure (.literal neg n 0,rest)
  | ⟨.tenths c p,_⟩::rest => pure (.literal neg c p,rest)
  | _ =>
    guard (!neg)
    pure (.nan,← take [.word "Number",.dot,.word "NaN"] t)

def object : Read Method := fun t => do
  let ⟨.word method,_⟩::t ← take [.lc] t | none
  let t ← take [.arrow] (← noBreak (← take [.colon,.lp,.rp] t))
  match method,t with
  | "valueOf",⟨.number n,_⟩::rest => pure (.valueOf n,← take [.rc] rest)
  | "toString",⟨.str s,_⟩::rest => pure (.toString s,← take [.rc] rest)
  | _,_ => none

def argument : Read Input := fun t => do
  match t with
  | ⟨.str s,_⟩::rest => pure (.text s,rest)
  | ⟨.word "true",_⟩::rest => pure (.flag true,rest)
  | ⟨.word "false",_⟩::rest => pure (.flag false,rest)
  | ⟨.lc,_⟩::_ =>
    let (m,t) ← object t
    pure (.object m,t)
  | ⟨.word "hide",_⟩::rest =>
    let (n,t) ← number (← take [.lp,.number 3,.comma] rest)
    pure (.hideThree n,← take [.rp] t)
  | _ =>
    let (n,t) ← number t
    pure (.number n,t)

def start := take [.word "Atomics",.dot,.word "isLockFree",.lp]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def operand : Read Expr := fun t => do
  let (x,t) ← argument (← start t)
  pure (.query x,← take [.rp] t)

def message : Read Text := fun t => do
  let (s,t) ← textToken (← take [.comma] t)
  pure (s,← take [.rp,.semi] t)

def returning (t : Tokens) := do noBreak (← take [.word "return"] t)

end JsProof.Test262.AtomicLockFree
