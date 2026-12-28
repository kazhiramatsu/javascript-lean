import Test262IteratorFromSyntax

/-!
All assertions and the exact wrapper operations are consumed.
Function-scoped generator references are separated from the receiver
binding. The fallback case tests the actual iterator property value,
including an explicit null or undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

namespace Read
open IteratorStream.Read (checkStart list)

def wrap (t : Tokens) : Option Tokens := do
  take [.word "iter",.rp,.semi] (← fromCall (← take [.word "let",.word "wrapper",.eq] t))

def wrapped (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "iter",.eq,.lc,.rc,.semi,.word "const",
    .word "wrapper",.eq] t
  let t ← take [.word "iter",.rp,.semi,.word "const",.word "result",.eq,
    .word "wrapper",.dot,.word "return",.lp,.rp,.semi,.word "assert",.lp,
    .word "result",.dot,.word "hasOwnProperty",.lp,.str (GeneratorMeta.ascii "value"),.rp,
    .rp,.semi] (← fromCall t)
  let (v,t) ← datum (← take [.word "result",.dot,.word "value",.comma] (← checkStart t))
  let (d,t) ← boolean (← take [.word "result",.dot,.word "done",.comma] (← checkStart (← close t)))
  let [] ← close t | none
  return .returns ⟨d,v⟩

def parent := take [.word "Object",.dot,.word "getPrototypeOf",.lp]
def inherits (t : Tokens) : Option Program := do
  let (result,t) ← result (← take [.word "let",.word "iter",.eq,.lc,.word "next",.lp,.rp,
    .lc,.word "return"] t)
  let name := "WrapForValidIteratorPrototype"
  let t ← fromCall (← parent (← take [.semi,.rc,.comma,.rc,.semi,.word "const",.word name,.eq] t))
  let t ← parent (← checkStart (← take [.word "iter",.rp,.rp,.semi] t))
  let t ← close (← take [.word name,.rp,.comma,.word "Iterator",.dot,.word "prototype"] t)
  let t ← parent (← checkStart (← take [.word "class",.word "SubIterator",.word "extends",
    .word "Iterator",.lc,.rc] t))
  let t ← close (← take [.word "SubIterator",.dot,.word "from",.lp,.word "iter",
    .rp,.rp,.comma,.word name] t)
  let (g,t) ← source "g" t
  let t ← parent (← take [.word "const",.word "GeneratorPrototype",.eq] t)
  let t ← fromCall (← parent (← checkStart (← take [.word "g",.lp,.rp,.rp,.semi] t)))
  let [] ← close (← take [.word "g",.lp,.rp,.rp,.rp,.comma,.word "GeneratorPrototype"] t) | none
  return .inherits result g

def forwards (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  let t ← take [.word "let",.word "n",.eq,.word "g",.lp,.rp,.semi,.word "let",
    .word "iter",.eq,.lc,.word "next",.lp,.rp,.lc,.word "return",.word "n",
    .dot,.word "next",.lp,.rp,.semi,.rc,.comma,.rc,.semi] t
  let (xs,[]) ← expected (← take [.word "iter",.rp,.rp] (← fromCall (← collect t))) | none
  return .forwards g xs

def method (name target : String) : Reader ObjectResult := fun t => do
  let t ← take [.word name,.lp,.rp,.lc,.word target,.eq,.word "arguments",.dot,.word "length",
    .semi,.word "return"] t
  let (v,t) ← result t
  return (v,← take [.semi,.rc,.comma] t)

def arityCall (name target : String) (o : ObjectResult) : Reader Arity := fun t => do
  let (xs,t) ← IteratorStream.Read.commaList datum .rp 10
    (← take [.word "wrapper",.dot,.word name,.lp] t)
  let (n,t) ← count target (← take [.semi] t)
  return (⟨o,xs,n⟩,t)

def arity (t : Tokens) : Option Program := do
  let (x,t) ← method "next" "nextArgs" (← take [.word "let",.word "nextArgs",.semi,
    .word "let",.word "returnArgs",.semi,.word "let",.word "iter",.eq,.lc] t)
  let (y,t) ← method "return" "returnArgs" t
  let (a,t) ← arityCall "next" "nextArgs" x (← wrap (← take [.rc,.semi] t))
  let (b,[]) ← arityCall "return" "returnArgs" y t | none
  return .arity a b

def delayed (name : String) : Reader (Text × Datum) := fun t => do
  let (label,t) ← text (← take [.word "get",.word name,.lp,.rp,.lc,.word "gets",.dot,
    .word "push",.lp] t)
  let (v,t) ← datum (← take [.rp,.semi,.word "return"] t)
  return ((label,v),← take [.semi,.rc,.comma] t)

def returning (t : Tokens) : Option Tokens := do
  take [.lc,.word "next",.lp,.rp,.lc,.word "return"]
    (← fromCall (← take [.word "wrapper",.eq] t))

def nextAssertion (t : Tokens) : Option Tokens := do
  let t ← checkStart (← take [.semi,.rc,.comma,.rc,.rp,.semi] t)
  take [.word "wrapper",.dot,.word "next",.lp,.rp,.comma] t

def observed (t : Tokens) : Option Program := do
  let ((a,.flag d),t) ← delayed "done" (← take [.word "let",.word "gets",.eq,.lb,.rb,.semi,
    .word "let",.word "result",.eq,.lc] t) | none
  let ((b,v),t) ← delayed "value" t
  let t ← returning (← take [.rc,.semi,.word "let"] t)
  let t ← nextAssertion (← take [.word "result"] t)
  let t ← close (← take [.word "result"] t)
  let (reads,t) ← expected (← take [.word "gets"] (← compare t))
  let (x,t) ← datum (← returning t)
  let (y,t) ← datum (← nextAssertion t)
  let [] ← close t | none
  return .through ⟨a,b,⟨d,v⟩,reads,x,y⟩

def fallbackItem (initial : Bool) : Reader Fallback := fun t => do
  let t ← if initial then take [.word "let"] t else some t
  let t ← take [.word "iter",.eq,.lp,.word "function",.lp,.rp,.lc,.word "let",.word "n",
    .eq,.word "g",.lp,.rp,.semi,.word "return",.lc,.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.colon] t
  let (v,t) ← datum t
  let t ← take [.comma,.word "next",.colon,.lp,.rp,.arrow,.word "n",.dot,.word "next",.lp,
    .rp,.comma,.rc,.semi,.rc,.rp,.lp,.rp,.semi] t
  if let some t := attempt "TypeError" t then
    let t ← close (← take [.word "iter",.rp,.semi,.rc] (← fromCall t))
    return (⟨v,none⟩,t)
  let (xs,t) ← expected (← take [.word "iter",.rp,.rp] (← fromCall (← collect t)))
  return (⟨v,some xs⟩,t)

def fallback (t : Tokens) : Option Program := do
  let (g,t) ← source "g" t
  let (x,t) ← fallbackItem true t
  let tests ← many (fallbackItem false) 6 t
  guard ((x::tests).any (fun item => item.expected.isSome))
  return .fallback g (x::tests)

end Read

def parse (t : Tokens) : Option Program :=
  Read.callable t <|> (Read.items Read.conversion t).map Program.convert <|>
    (Read.items Read.comparison t).map Program.compare <|> Read.counted t <|>
    Read.throwing t <|> Read.wrapped t <|> Read.inherits t <|> Read.forwards t <|>
    Read.arity t <|> Read.observed t <|> Read.fallback t
end JsProof.Test262.IteratorFrom
