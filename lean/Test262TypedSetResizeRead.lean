import Test262IteratorStableSyntax

/-!
A single declaration of CreateSourceProxy governs every subsequent loop.
The two signatures differ in both the arity of the call and the site of
the resize. Numeric equality on the request count and string equality on
the length key are both parsed as the actual loose comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

structure Call where
  region : Region
  trigger : Option Nat
  after : Nat
  count : Nat
  range : Bool
  view : Option (List Datum)
  whole : List Datum
  deriving Lean.ToExpr

inductive Piece where
  | helper (indexed : Bool)
  | loop (c : Call)
  deriving Lean.ToExpr

structure Program where
  indexed : Bool
  cases : List Call
  deriving Lean.ToExpr

namespace Read

def resize := take [.word "rab",.dot,.word "resize",.lp,.word "resizeTo",.rp,.semi]

def helper : Reader Piece := fun t => do
  let t ← take [.word "function",.word "CreateSourceProxy",.lp,.word "length",.comma,.word "rab",.comma] t
  let (indexed,t) := match take [.word "resizeAt",.comma] t with
    | none => (false,t)
    | some r => (true,r)
  let t ← take [.word "resizeTo",.rp,.lc] t
  let t ← if indexed then take [.word "let",.word "requestedIndices",.eq,.lb,.rb,.semi] t else some t
  let t ← take [.word "return",.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc] t
  let t ← take [.word "get",.lp,.word "target",.comma,.word "prop",.comma,.word "receiver",.rp,.lc] t
  let t ← take [.word "if",.lp,.word "prop",.word "==",.str (Assignments.ascii "length"),.rp,.lc] t
  let t ← if indexed then some t else resize t
  let t ← take [.word "return",.word "length",.semi,.rc] t
  let t ← if indexed then do
      let t ← take [.word "requestedIndices",.dot,.word "push",.lp,.word "prop",.rp,.semi] t
      let t ← take [.word "if",.lp,.word "requestedIndices",.dot,.word "length",
        .word "==",.word "resizeAt",.rp,.lc] t
      take [.rc] (← resize t)
    else some t
  let t ← take [.word "return",.word "true",.semi,.rc,.rc,.rp,.semi,.rc] t
  return (.helper indexed,t)

def config : Reader (Option Nat × Nat) := fun t => do
  let (trigger,t) ← if let some t := take [.word "const",.word "resizeAt",.eq] t then do
      let (n,t) ← nat t
      pure (some n,← take [.semi] t)
    else some (none,t)
  let (n,t) ← width (← take [.word "const",.word "resizeTo",.eq] t)
  return ((trigger,n),← take [.semi] t)

def invoke (name : String) (trigger : Option Nat) : Reader (Bool × Nat) := fun t => do
  let (throws,t) := match take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp,.arrow,.lc] t with
    | some r => (true,r)
    | none => (false,t)
  let (n,t) ← nat (← take [.word name,.dot,.word "set",.lp,.word "CreateSourceProxy",.lp] t)
  let t ← take [.comma,.word "rab",.comma] t
  let t ← if trigger.isSome then take [.word "resizeAt",.comma] t else some t
  let t ← take [.word "resizeTo",.rp,.rp,.semi] t
  let t ← if throws then take [.rc,.rp,.semi] t else some t
  return ((throws,n),t)

def assertion (name : Option String) : Reader (List Datum) := fun t => do
  let t ← take [.word "ToNumbers",.lp] (← compare t)
  let t ← match name with
    | some s => take [.word s] t
    | none => take [.word "new",.word "ctor",.lp,.word "rab",.rp] t
  let (xs,t) ← items 9 (← take [.rp,.comma,.lb] t)
  return (xs,← take [.rp,.semi] t)

def one : Reader Piece := fun t => do
  let t ← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] (← take loop t)
  let (site,t) ← IteratorResize.Read.site t
  let ((trigger,size),t) ← config t
  let ((throws,n),t) ← invoke site.name.text trigger t
  let (view,t) := match assertion (some site.name.text) t with
    | some (xs,r) => (some xs,r)
    | none => (none,t)
  let (xs,t) ← assertion none t
  return (.loop ⟨site.region,trigger,size,n,throws,view,xs⟩,← take [.rc] t)

def piece : Reader Piece := fun t => helper t <|> one t

def many : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← piece t
    return p::(← many n t)

end Read

def read (s : String) : Option Piece := do
  let t ← (lexAll s).toOption
  let (p,[]) ← Read.piece t | none
  return p

def loops : List Piece → Option (List Call)
  | [] => some []
  | .loop c :: t => (loops t).map (c::·)
  | _ => none

def grouped : List Piece → Option Program
  | .helper indexed :: tail => (loops tail).map (⟨indexed,·⟩)
  | _ => none

def parse (t : Tokens) := (Read.many t.length t).bind grouped
end JsProof.Test262.TypedSetResize
