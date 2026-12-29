import Test262AtomicViewsRun

/-!
Decimal and hexadecimal integers, with an optional contiguous BigInt suffix.
The ordinary Number inputs have exact safe-integer magnitude. Leading zeros,
empty hexadecimal bodies and identifier tails are outside the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

def digitValue (base : Nat) (c : Char) : Option Nat :=
  if digit c then some (c.toNat-48)
  else if base = 16 ∧ 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat-55)
  else if base = 16 ∧ 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat-87)
  else none

def numeral (base value : Nat) : Runtime.Input → Nat × Runtime.Input
  | [] => (value,[])
  | c::cs =>
    match digitValue base c with
    | some k => numeral base (value*base+k) cs
    | none => (value,c::cs)

/-- A decimal-only word is reserved for a BigInt literal. IdentifierName
tokens emitted by the underlying lexer never start with a decimal digit. -/
def numeric (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) := do
  let (n,t) ← match c,cs with
    | '0','x'::h::tail => do pure (numeral 16 (← digitValue 16 h) tail)
    | '0',_ => do
      guard (!cs.head?.any digit)
      pure (0,cs)
    | _,_ => do pure (numeral 10 (← digitValue 10 c) cs)
  guard (n ≤ 9007199254740991)
  let (token,t) := match t with
    | 'n'::more => (Lexeme.word (toString n),more)
    | _ => (.number n,t)
  guard (!t.head?.any idPart)
  pure (.symbol token,t)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  if digit c then numeric c cs else Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported atomic view token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

open AsyncFromSync (take textToken)

def asNat (digits : String) : Option Nat := do
  let first::rest := bytes digits | none
  let (n,[]) := numeral 10 (← digitValue 10 first) rest | none
  pure n

def scalar : Read Scalar
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.negativeZero,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => some (.number (-(n:Int)),t)
  | ⟨.word digits,_⟩::t => do pure (.big (← asNat digits),t)
  | ⟨.minus,_⟩::⟨.word digits,_⟩::t => do pure (.big (-((← asNat digits) : Int)),t)
  | _ => none

def operands : Read (List Scalar)
  | ⟨.rp,_⟩::t => some ([],t)
  | ⟨.comma,_⟩::t => do
    let (a,t) ← scalar t
    match t with
    | ⟨.rp,_⟩::more => pure ([a],more)
    | ⟨.comma,_⟩::more =>
      let (b,t) ← scalar more
      pure ([a,b],← take [.rp] t)
    | _ => none
  | _ => none

def method : Read AtomicAccess.Op := fun t => do
  let ⟨.word name,_⟩::t ← take [.word "Atomics",.dot] t | none
  pure (← AtomicAccess.opName name,← take [.lp,.word "view",.comma] t)

def callStep (op : AtomicAccess.Op) : Read Step := fun t => do
  let (args,t) ← operands t
  pure (← AtomicCell.applyOp op args,t)

end JsProof.Test262.AtomicViews
