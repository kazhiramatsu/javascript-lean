import Test262AsyncPromiseDispatchSyntax

/-!
Contiguous rest and spread are one token. Two separated dots cannot
stand in for part of an ellipsis. The shared lexer preserves all line
boundaries, including inside comments, for arrows, postfix ++ and return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open JsProof.Test262.Runtime (Lexeme)
open AsyncPromiseIter (take asciiKey noBreak number quoted)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.', '.' :: '.' :: rest => some (.symbol (.word "..."),rest)
  | _,_ => do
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
  | none => reject "syntax" "unsupported Promise dispatch token"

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

def declaration (name : String) (ts : Tokens) := take [.word "let",.word name,.eq] ts

def counter (name : String) (ts : Tokens) : Option Tokens := do
  take [.number 0,.semi] (← declaration name ts)

def increment (name : String) (ts : Tokens) :=
  take [.word name,.addEq,.number 1,.semi] ts

def returning (ts : Tokens) : Option Tokens := do noBreak (← take [.word "return"] ts)

def arrow (ts : Tokens) : Option Tokens := do take [.arrow] (← noBreak ts)

def zeroArgs (ts : Tokens) : Option Tokens := do arrow (← take [.lp,.rp] ts)

def spread (ts : Tokens) := take [.lp,.word "...",.word "args",.rp] ts

def beginFunction (ts : Tokens) : Option Tokens := do
  take [.lc] (← spread (← take [.word "function"] ts))

def boundCall (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name] (← returning ts)
  take [.semi,.rc,.semi] (← spread ts)

def save (dest owner key : String) (ts : Tokens) : Option Tokens := do
  let ts ← declaration dest ts
  take [.word owner,.dot,.word key,.dot,.word "bind",.lp,.word owner,.rp,.semi] ts

def assertSame (ts : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp] ts

def endAssert (ts : Tokens) : Option Tokens := do
  if let some tail := take [.comma] ts then
    let (_,rest) ← quoted tail
    take [.rp,.semi] rest
  else take [.rp,.semi] ts

def lengthTest (name : String) : Reader Nat := fun ts => do
  let ts ← take [.word name,.dot,.word "length",.comma] (← assertSame ts)
  let (n,ts) ← number ts
  return (n,← endAssert ts)

def item : SourceValue → Reader Nat
  | .numeral _ => number
  | .resolved => fun ts => do
    return (0,← take [.word "Promise",.dot,.word "resolve",.lp,.rp] ts)
  | .rejected _ => fun ts => do
    let (n,ts) ← number (← take [.word "Promise",.dot,.word "reject",.lp] ts)
    return (n,← take [.rp] ts)

/-- Bounded grammar for ordinary dense literals. No elisions or implicit
commas are permitted. Runtime proofs over explicit inputs have no parser fuel. -/
def entries (kind : SourceValue) : Nat → Tokens → Option (List Nat × Tokens)
  | 0,ts => do return ([],← take [.rb] ts)
  | fuel+1,ts => do
    if let some tail := take [.rb] ts then return ([],tail)
    let (v,ts) ← item kind ts
    if let some tail := take [.rb] ts then return ([v],tail)
    let (xs,tail) ← entries kind fuel (← take [.comma] ts)
    return (v::xs,tail)

def array (name : String) (kind : SourceValue) : Reader (List Nat) := fun ts => do
  let (xs,tail) ← entries kind 32 (← take [.lb] (← declaration name ts))
  return (xs,← take [.semi] tail)

end JsProof.Test262.AsyncPromiseDispatch
