import Test262DynamicInvokeArguments

/-!
Extend the Script scanner only at a backtick or contiguous ellipsis. Template contents allow printable ASCII with at most one numeric interpolation and no escapes. Each synthetic word starts with a character forbidden at the beginning of an identifier. All payload tokens are emitted together by the same lexical step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke.Scan
open Values
open JsProof.Test262.Runtime (Input Token Tokens Lexeme)
open JsProof.Test262.Runtime

def segment : Input → Option (Text × Input)
  | [] => none
  | '`' :: rest => some ([], '`' :: rest)
  | '$' :: rest => some ([], '$' :: rest)
  | c :: cs => do
    guard (32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '\\')
    let (part,more) ← segment cs
    return (c.toNat :: part,more)

inductive Part where
  | common (p : Lex.Part)
  | plain (text : Text)
  | hole (head : Text) (n : Nat) (tail : Text)
  | spread

def template (cs : Input) : Option (Part × Input) := do
  let (head,tail) ← segment cs
  match tail with
  | '`' :: rest => return (.plain head,rest)
  | '$' :: '{' :: c :: more => do
    let (.symbol (.number n),'}' :: t) ← Lex.read true false c more | none
    let (s,'`' :: rest) ← segment t | none
    return (.hole head n s,rest)
  | _ => none

def part (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '`',_ => template cs
  | '.','.' :: '.' :: rest => some (.spread,rest)
  | _,_ => do
    let (p,t) ← Lex.read true line c cs
    return (.common p,t)

def Part.after : Part → Bool
  | .common p => p.after
  | _ => false

def Part.emit (line : Bool) (ts : Tokens) : Part → Tokens
  | .common p => p.emit line ts
  | .spread => ⟨.word "...",line⟩ :: ts
  | .plain text => ⟨.word "``",line⟩ :: ⟨.str text,false⟩ :: ts
  | .hole h n t => ⟨.word "`$`",line⟩ :: ⟨.str h,false⟩ :: ⟨.number n,false⟩ ::
      ⟨.str t,false⟩ :: ts

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← part line c cs
    let ts ← scan n p.after tail
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {n line cs ts} (h : scan n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,tail⟩,one,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨more,rest,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .next one (ih rest)

def tokens (strict : Bool) (source : String) : Option Tokens := do
  let cs ← Runtime.input strict source
  scan (cs.length+1) true cs

theorem complete {strict source ts} (ok : tokens strict source = some ts) :
    Scanned true (bytes source) ts := by
  unfold tokens at ok
  rw [Runtime.input_eq] at ok
  exact scanned (n := (bytes source).length + 1) ok

theorem same (strict : Bool) (source : String) :
    tokens strict source = tokens false source := by
  unfold tokens
  rw [Runtime.input_eq,Runtime.input_eq]

end JsProof.Test262.DynamicInvoke.Scan
