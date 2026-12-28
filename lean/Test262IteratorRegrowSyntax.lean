import Test262IteratorResize
import ObjectIteratorDenseList

/-!
Read a single complete outer constructor loop, including its four
view bindings and any script-defined iterator consumer. Keep borrowed
method creation distinct from the later Array.from iteration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Fill written extent Region Site Name Row Final
  Trace Plan HeapState layout owner method iterator heap)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width site loop helper throwing borrow name)


abbrev Kind := Indexed.Kind
abbrev Tokens := Lex.Tokens
def lexAll := IteratorResize.lexAll

structure Views where
  fixed : Region
  offset : Region
  tracks : Region
  tracksOffset : Region
  deriving Repr, Lean.ToExpr

def Views.get (v : Views) : Name → Region
  | .fixed => v.fixed
  | .offset => v.offset
  | .tracking => v.tracks
  | .trackingOffset => v.tracksOffset

inductive Command where
  | resize (n : Nat)
  | fill (n : Nat)
  | make (x : Name)
  | raise (x : Name)
  | compare (x : Name) (observed : List Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Kind
  initial : Nat
  views : Views
  commands : List Command
  deriving Repr, Lean.ToExpr

namespace Read

def valuesHeader : List KeyedTable.Read.Atom :=
  [.word "function",.word "IteratorToNumbers",.lp,.word "iterator",.rp,.lc,
    .word "const",.word "result",.eq,.lb,.rb,.semi,.word "for",.lp,.word "let",
    .word "value",.word "of",.word "iterator",.rp,.lc,.word "result",.dot,
    .word "push",.lp,.word "Number",.lp,.word "value",.rp,.rp,.semi,.rc,
    .word "return",.word "result",.semi,.rc]

def entryHeader (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "ValuesFromArrayEntries",.lp,.word "ta",.rp,.lc,
    .word "let",.word "result",.eq,.lb,.rb,.semi,.word "let",.word "expectedKey",.eq,
    .decimal 0,.semi,.word "for",.lp,.word "let",.lb,.word "key",.comma,.word "value",
    .rb,.word "of",.word "Array",.dot,.word "prototype",.dot,.word "entries",.dot,
    .word "call",.lp,.word "ta",.rp,.rp,.lc,.word "assert",.dot,.word "sameValue",
    .lp,.word "key",.comma,.word "expectedKey",.comma] ts
  let (_,t) ← text t
  take [.rp,.semi,.word "++",.word "expectedKey",.semi,.word "result",.dot,.word "push",
    .lp,.word "Number",.lp,.word "value",.rp,.rp,.semi,.rc,.word "return",.word "result",
    .semi,.rc] t

def mode : Reader Kind := fun ts => do
  if let some t := take helper ts then return (.entry,← entryHeader t)
  if let some t := take valuesHeader ts then return (.value,t)
  return (.key,ts)

def views : Reader Views := fun t => do
  let (.mk .fixed a,t) ← site t | none
  let (.mk .offset b,t) ← site t | none
  let (.mk .tracking c,t) ← site t | none
  let (.mk .trackingOffset d,t) ← site t | none
  return (⟨a,b,c,d⟩,t)

def fill : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,
    .semi,.word "i",.word "<"] t)
  return (n,← take [.semi,.word "++",.word "i",.rp,.lc,.word "taWrite",
    .lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,.word "taWrite",.comma,
    .decimal 2,.word "*",.word "i",.rp,.semi,.rc] t)

def call (k : Kind) : Reader Name := fun t => do
  let ((x,m),t) ← borrow (decide (k = Indexed.Kind.entry)) t
  guard (k = m)
  return (x,t)

def expect : Nat → Reader (List Nat)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (n,t) ← nat t
    if let some t := take [.rb] t then return ([n],t)
    let (xs,t) ← expect fuel (← take [.comma] t)
    return (n::xs,t)

def fromTokens : List KeyedTable.Read.Atom := [.word "Array",.dot,.word "from",.lp]

def compare (k : Kind) : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp] t
  let (x,t) ← match k with
    | .key => do call k (← take fromTokens t)
    | .value => do call k (← take [.word "IteratorToNumbers",.lp] t)
    | .entry => do name (← take [.word "ValuesFromArrayEntries",.lp] t)
  let (xs,t) ← expect 9 (← take [.rp,.comma,.lb] t)
  return (.compare x xs,← take [.rp,.semi] t)

def command (k : Kind) : Reader Command := fun t => do
  if let some ts := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,ts) ← width ts
    return (.resize n,← take [.rp,.semi] ts)
  if let some (n,ts) := fill t then return (.fill n,ts)
  if let some ts := take throwing t then
    let (x,ts) ← call k (← take fromTokens ts)
    return (.raise x,← take [.rp,.semi,.rc,.rp,.semi] ts)
  if let some (x,ts) := call k t then return (.make x,← take [.semi] ts)
  compare k t

def commands (k : Kind) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | fuel+1,t => do
    if let some [] := take [.rc] t then return []
    let (action,t) ← command k t
    return action :: (← commands k fuel t)

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← Read.mode t
  let (n,t) ← width (← take [.word "CreateResizableArrayBuffer",.lp] (← take loop t))
  let (limit,t) ← width (← take [.comma] t)
  guard (limit = 8)
  let (views,t) ← Read.views (← take [.rp,.semi] t)
  let (count,t) ← Read.fill (← take [.word "const",.word "taWrite",.eq,.word "new",
    .word "ctor",.lp,.word "rab",.rp,.semi] t)
  guard (count = n)
  let cmds ← Read.commands k 64 t
  return ⟨k,n,views,cmds⟩
end JsProof.Test262.IteratorRegrow
