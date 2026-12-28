import ObjectKeyedGroupLaws
import Test262KeyedAdder
import ObjectStringIterator
import Test262BinaryOrder
import ObjectExoticPrimitive
import ObjectKeys

/-!
Source algebra for Map.groupBy and Object.groupBy. Keep callback index
assertions, string receivers and coercible objects distinct. The this
probe always requires an explicitly strict Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)

abbrev Tokens := KeyedTable.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '%','='::_ => none
  | '%',rest => some (.word "%",1,rest)
  | _,_ => KeyedScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported groupBy token"
  else reject "syntax" "unsupported Unicode line separator"


inductive Expr where
  | literal (value : Datum)
  | bound
  deriving Repr, Lean.ToExpr

inductive Source where
  | array (xs : List Expr)
  | string (s : Text)
  | missing (method : Datum)
  | nextThrows
  | endless (v : Datum)
  deriving Repr, Lean.ToExpr

structure Coercer where
  count : Bool
  value : Datum
  deriving Repr, Lean.ToExpr

inductive Body where
  | identity
  | length
  | parity (yes no : Datum)
  | less (right : Text) (yes no : Datum)
  | constant (x : Expr)
  | inspectArgs (arity : Datum) (value : Datum)
  | inspectThis (expected value : Datum)
  | fail
  | badKey
  | primitive (d : Datum)
  | blank
  deriving Repr, Lean.ToExpr

inductive Expected where
  | typeError
  | testError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Check where
  | calls (d : Datum)
  | closes (d : Datum)
  | size (d : Datum)
  | distinct
  | instance (d : Datum)
  | prototype (d : Datum)
  | inherited (d : Datum)
  | keys (xs : List Expr)
  | items (k : Expr) (xs : List Expr)
  deriving Repr, Lean.ToExpr

structure Exercise where
  mode : Mode
  source : Source
  callback : Body
  object : Option Coercer := none
  expected : Option Expected := none
  checks : List Check := []
  deriving Repr, Lean.ToExpr

def Body.strict : Body → Bool
  | .inspectThis .. => true
  | _ => false

def Check.compare : Check → Bool
  | .keys .. | .items .. => true
  | _ => false

structure Program where
  body : List Exercise
  deriving Repr, Lean.ToExpr

def Program.strict (p : Program) := p.body.any fun x => x.callback.strict
def Program.helper (p : Program) := p.body.any fun x => x.checks.any Check.compare

namespace Read
open KeyedTable.Read (Reader take word datum items text label)

def mode : Reader Mode := fun t => do
  let (x,t) ← word t
  let t ← take [.dot,.word "groupBy",.lp] t
  match x with
  | "Map" => return (.collection,t)
  | "Object" => return (.property,t)
  | _ => none

def expr (obj : Option String) : Reader Expr := fun t => do
  if let some (d,t) := datum t then return (.literal d,t)
  let some x := obj | none
  return (.bound,← take [.word x] t)

def array (obj : Option String) : Reader (List Expr) := fun t => do
  items (expr obj) .rb 32 (← take [.lb] t)

def literal (obj : Option String) : Reader Source := fun t => do
  if let some (s,t) := text t then return (.string s,t)
  let (xs,t) ← array obj t
  return (.array xs,t)

def close (t : Tokens) := take [.rc] ((take [.semi] t).getD t)

def thrown (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp] t
  let t := ((text t).map Prod.snd).getD t
  close (← take [.rp] t)

def count (x : String) (t : Tokens) : Option Tokens := do
  let t ← KeyedScan.postfixInc (← take [.word x] t)
  take [.semi] t

def check (t : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp] t

def result : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.comma] t)
  return (d,← take [.semi] (← label t))

def constant : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.word "return"] t)
  return (d,← close t)

end Read
end JsProof.Test262.KeyedGroup
