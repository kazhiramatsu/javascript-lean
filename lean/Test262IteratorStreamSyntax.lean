import Test262IteratorTraceCommands
import ObjectCallbackFrames
import NumberOrder

/-!
A stream grammar for interleaved direct and helper requests. Use the
same restricted byte scanner with maximal munch for prefix decrement.
Operators remain punctuation and can never pass the identifier checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

abbrev Tokens := Lex.Tokens

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '-', '-'::'>'::_ => none
  | '-', '-'::rest => some (.word "--",2,rest)
  | '<','!'::'-'::'-'::_ => none
  | '<', '='::_ | '>', '='::_ => KeyedScan.atom line c cs
  | '<', _ => some (.word "<",1,cs)
  | '>', _ => some (.word ">",1,cs)
  | '!', '='::'='::rest => some (.word "!==",3,rest)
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
    let (kind,width,tail) ← punctuation line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported iterator stream token"
  else reject "syntax" "unsupported Unicode line separator"

theorem hidden_comments (b : Bool) (tail : List Char) :
    punctuation b '<' ('!'::'-'::'-'::tail) = none ∧
    punctuation b '-' ('-'::'>'::tail) = none := ⟨rfl,rfl⟩

inductive Source where
  | yields (xs : List Datum)
  | loop (up : Bool) (start bound : Nat)
  | forever (start : Nat)
  deriving Repr, Lean.ToExpr

inductive Leaf where
  | literal (value : Datum)
  | localVar (x : String)
  deriving Repr, Lean.ToExpr

inductive Binary where
  | lt | gt | ne | mul
  deriving Repr, Lean.ToExpr

inductive Term where
  | single (x : Leaf)
  | many (xs : List Leaf)
  | binary (x : Leaf) (op : Binary) (y : Leaf)
  deriving Repr, Lean.ToExpr

inductive End where
  | give (v : Term)
  | pass
  | raise
  deriving Repr, Lean.ToExpr

structure Arm where
  label : Text
  checks : List (String × Leaf)
  increment : Option String
  exit : End
  deriving Repr, Lean.ToExpr

structure Callback where
  params : List String := []
  thisCheck : Option String := none
  branches : Option (String × List Arm) := none
  increment : Option String := none
  exit : End := .pass
  deriving Repr, Lean.ToExpr

inductive Argument where
  | limit (x : Number)
  | callback (fn : Callback) (seed : Option Leaf)
  | none
  deriving Repr, Lean.ToExpr

inductive Call where
  | invoke (method : Method) (args : Argument)
  | request (q : Request)
  deriving Repr, Lean.ToExpr

inductive Base where
  | reference (x : String)
  | constant (v : Datum)
  | generator
  | iife (source : Source)
  | arrayIterator (xs : List Datum)
  | fresh
  | thisCall
  deriving Repr, Lean.ToExpr

structure Expr where
  base : Base
  chain : List Call
  deriving Repr, Lean.ToExpr

inductive Inspect where
  | expression (e : Expr)
  | typeOf (e : Expr)
  | returnProp (x : String)
  deriving Repr, Lean.ToExpr

inductive Destructure where
  | bind | update
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | define (code : Source)
  | assign (how : Binding) (x : String) (e : Expr)
  | unpackResult (how : Destructure) (doneFirst : Bool) (e : Expr)
  | block (localLimit : Option (String × Number)) (doneFirst : Bool) (e : Expr) (checks : List (String × Leaf))
  | same (actual : Inspect) (expected : Leaf)
  | observe (e : Expr) (error : Bool)
  | compare (fromArray : Bool) (e : Expr) (expected : List Leaf)
  | drain (x : String) (e : Expr)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Cmd
  helper : Bool
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IteratorStream
