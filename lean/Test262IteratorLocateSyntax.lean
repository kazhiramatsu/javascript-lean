import Test262IteratorStableTape
import Test262IteratorResizeCallbackProbe
import ObjectArrayJoin

/-!
Queries borrow search or join directly, without reading methods from
the view itself. The scanner recognises a single division slash only
in addition to the ordinary operators and comments. It can be consumed
only inside the fixed Math.floor(i / 2) production.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/','='::_ => none
  | '/',_ => some (.word "/",1,cs)
  | _,_ => IteratorStable.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← punctuation line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported typed-array lookup token"
  else reject "syntax" "unsupported Unicode line separator"


inductive Call (α : Type) where
  | search (method : Method) (needle : Option α) (start : Option Number) (expected : Datum)
  | join (expected : Text)
  deriving Repr, Lean.ToExpr

structure Statement (α : Type) where
  view : Name
  call : Call α
  deriving Repr, Lean.ToExpr

abbrev Raw := Statement String
abbrev Query := Statement Nat

inductive Line where
  | change (mutation : Mutation)
  | paired (limit : Nat)
  | bind (x : String) (n : Nat)
  | observe (q : Raw)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | setup (s : Setup)
  | command (x : Line)
  | close
  deriving Repr, Lean.ToExpr

structure Script where
  setup : Setup
  actions : List (Action Query)
  deriving Repr, Lean.ToExpr

namespace Read

def variableName : Reader String := fun t => do
  let (x,t) ← word t
  guard (x == "n0" || x == "n1" || x == "n2" || x == "n4" || x == "n8")
  return (x,t)

def declaration : Reader Line := fun t => do
  let (x,t) ← variableName (← take [.word "let"] t)
  let (n,t) ← nat (← take [.eq,.word "MayNeedBigInt",.lp,.word "fixedLength",.comma] t)
  guard (n ≤ 10)
  return (.bind x n,← take [.rp,.semi] t)

def paired : Reader Line := fun t => do
  let (n,t) ← nat (← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<"] t)
  guard (n ≤ 8)
  return (.paired n,← take [.semi,.word "++",.word "i",.rp,.lc,.word "taWrite",.lb,
    .word "i",.rb,.eq,.word "MayNeedBigInt",.lp,.word "taWrite",.comma,.word "Math",
    .dot,.word "floor",.lp,.word "i",.word "/",.decimal 2,.rp,.rp,.semi,.rc] t)

def header : Reader (String × Name) := fun t => do
  let (s,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let (x,t) ← name (← take [.dot,.word "call",.lp] t)
  return ((s,x),t)

def arguments : Reader (Option String × Option Number) := fun t => do
  let t ← take [.comma] t
  let (x,t) ← match take [.word "undefined"] t with
    | some t => some (none,t)
    | none => do
      let (x,t) ← variableName t
      pure (some x,t)
  if let some t := take [.comma] t then
    let (n,t) ← KeyedTable.Read.number t
    return ((x,some n),← take [.rp] t)
  return ((x,none),← take [.rp] t)

def query : Reader Raw := fun t => do
  if let some t := IteratorResizeCallback.Read.same t then
    let ((s,x),t) ← header t
    if s = "join" then
      let (v,t) ← text (← take [.rp,.comma] t)
      return (⟨x,.join v⟩,← take [.rp,.semi] t)
    let m ← match s with
      | "indexOf" => some Method.indexOf
      | "lastIndexOf" => some Method.lastIndexOf
      | _ => none
    let ((needle,start),t) ← arguments t
    let (d,t) ← datum (← take [.comma] t)
    return (⟨x,.search m needle start d⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let (("includes",x),t) ← header (neg.getD t) | none
  let ((needle,start),t) ← arguments t
  return (⟨x,.search .includes needle start (.flag neg.isNone)⟩,← take [.rp,.semi] t)

def one : Reader Piece := fun t => do
  if let some (s,t) := IteratorStable.Read.setup t then return (.setup s,t)
  if let some t := take [.rc] t then return (.close,t)
  if let some (m,t) := IteratorStable.Read.mutation t then return (.command (.change m),t)
  if let some (f,t) := paired t then return (.command f,t)
  if let some (d,t) := declaration t then return (.command d,t)
  let (q,t) ← query t
  return (.command (.observe q),t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← one t
    return p::(← parts fuel t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.IteratorLocate
