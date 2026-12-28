import Test262ApplyEffectsData

/-!
Source language for calls through the two apply methods. A numeric
slot, an absent slot and an explicit undefined remain distinct until Get.
Array holes have no own property. The host permission to compile strings
is exposed by the zero-argument Function constructor alone.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

inductive Slot where
  | length | index (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Slot.key : Slot → Objects.Key
  | .length => lengthKey
  | .index n => indexKey n

inductive Entry where
  | data (value : V)
  | getter
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Literal := List (Slot × Entry)

def Entry.descriptor : Entry → Objects.Descriptor
  | .data v => .fresh v
  | .getter => .accessor (some throwing) none true true

def literal (es : Literal) :=
  es.foldl (fun o kv => o.put kv.1.key kv.2.descriptor) (plain objectProto)

inductive Exception where
  | sentinel | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Input where
  | omitted
  | primitive (v : V)
  | fields (es : Literal)
  deriving Repr, DecidableEq, Lean.ToExpr

def Input.setup (h : Store) : Input → V × Store
  | .omitted => (.undef,h)
  | .primitive x => (x,h)
  | .fields es =>
    let (id,t) := h.allocate (literal es)
    (.object id,t)

structure ThrowCase where
  value : Input
  expected : Exception
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Position where
  | count | bound | size | argument (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  atPos : Position
  expected : V
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Kind where
  | function | object | number | boolean
  deriving Repr, DecidableEq, Lean.ToExpr

structure RestCase where
  source : Kind
  size : Nat
  expected : List V
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | direct (es : Literal) (expected : Exception)
  | rejects (ps : List ThrowCase) (count : Nat)
  | identity (self : V) (slots : List (Option V))
  | report (slots : List (Option V)) (tests : List Assertion)
  | rest (ps : List RestCase) (count : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.restMode : Program → Bool
  | .rest .. => true
  | _ => false

/-- Restrict host compilation to the empty Function body. -/
def Program.requiresCompile : Program → Bool
  | .rest ps _ => ps.any (fun p => p.source == .function)
  | _ => false

open JsProof.Test262.Runtime (Tokens Lexeme)

abbrev Stream := List Lexeme
abbrev Reader (A : Type) := Stream → Option (A × Stream)

/-- Ellipsis is a single token here. It cannot be formed by three dot
    tokens separated by comments. The sentinel is not a Word spelling. -/
def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'.'::'.'::'.'::tail => do
    return ⟨.word "...",line⟩ :: (← scan n false tail)
  | n+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan n part.after tail
    return part.emit line ts

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported apply expression"
  return ts

def lines : Tokens → Bool
  | a::b::rest =>
    (!b.line || !(a.lexeme == .word "throw" || a.lexeme == .word "return" ||
                  b.lexeme == .increment || b.lexeme == .arrow)) &&
      lines (b::rest)
  | _ => true

end JsProof.Test262.ApplyEffects
