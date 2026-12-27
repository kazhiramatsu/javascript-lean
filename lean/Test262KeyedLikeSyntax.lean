import Test262KeyedCombine
import Test262GeneratorMethodResume

/-!
Set-like classes, objects and arrays can expose different sizes and keys.
Read a disjunction only as an adjacent || token. Decline line terminators
after yield, including a newline hidden in a block comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

abbrev Tokens := KeyedScan.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '|','|'::rest => some (.logical .orOp,2,rest)
  | _,_ => KeyedScan.atom line c cs

def restricted : Tokens → Bool
  | ⟨.word "yield",_,_⟩::_ => true
  | t => ArrayScan.restricted t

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
    guard (!(line && restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported Set method token"
  else reject "syntax" "unsupported Unicode line separator"


structure Branch where
  values : List Datum
  result : Bool
  deriving Repr, Lean.ToExpr

inductive Keys where
  | failCall
  | failNext
  | generator (values : List Datum)
  | values (values : List Datum)
  deriving Repr, Lean.ToExpr

inductive Style where
  | instanceOfClass
  | object
  | array (items : List Datum)
  deriving Repr, Lean.ToExpr

structure Shape where
  style : Style
  count : Number
  has : List Branch
  keys : Keys
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | shape (b : Binding) (name : String) (body : Shape)
  | assign (b : Binding) (name : String) (call : Call)
  | check (call : Call) (expected : Bool)
  | ordinary (cmd : KeyedCombine.Cmd)
  deriving Repr, Lean.ToExpr

def Cmd.creates : Cmd → Bool
  | .shape .. => true
  | _ => false

def Cmd.calls : Cmd → Bool
  | .assign .. | .check .. => true
  | _ => false

def Cmd.observes : Cmd → Bool
  | .check .. => true
  | .ordinary c => c.observes
  | _ => false

def Cmd.helper : Cmd → Bool
  | .ordinary c => c.compareArray
  | _ => false

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.body.any Cmd.helper
end JsProof.Test262.KeyedLike
