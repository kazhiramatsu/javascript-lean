import ObjectIteratorObserved
import Test262IteratorFrom

/-!
Three views of the same proxy observer. All expectations come from
the source, including the two independent object names given to the
harness and each log element. The only observed method is return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text datum)
open IteratorPlan (staticRead iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root stuck)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open IteratorStream (completed complete_ok)
open IteratorShape (fromId)
open IteratorFrom (ObjectResult initial cfg returnFn func)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorFrom.lexAll

inductive ResultKind where
  | fresh
  | identity
  deriving Repr, Lean.ToExpr

structure Setup where
  output : ObjectResult
  kind : ResultKind
  readName : Text
  callName : Option Text
  deriving Repr, Lean.ToExpr

inductive Check where
  | valid (acquired returned : List Datum) (same : Bool)
  | invalid (log : List Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  check : Check
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorFrom.Read (close attempt expected compare boolean)
open IteratorStream.Read (checkStart)

def calls := take [.word "const",.word "calls",.eq,.lb,.rb,.semi]
def target := take [.word "const",.word "originalIter",.eq]
def start := take [.lc,.word "return",.lp,.rp,.lc,.word "return"]
def finish := take [.semi,.rc,.comma,.rc]
def observer := take [.word "const",.word "iter",.eq,.word "TemporalHelpers",.dot,
  .word "propertyBagObserver",.lp,.word "calls",.comma]
def wrapping := take [.word "const",.word "wrapper",.eq,.word "Iterator",.dot,
  .word "from",.lp,.word "iter",.rp,.semi]
def callReturn := take [.word "wrapper",.dot,.word "return",.lp,.rp]
def prototype := "WrapForValidIteratorPrototype"

def result : Reader ObjectResult := fun t => do
  let (v,t) ← datum (← take [.lc,.word "value",.colon] t)
  let (d,t) ← boolean (← take [.comma,.word "done",.colon] t)
  return (⟨d,v⟩,← take [.rc] t)

def log : Reader (List Datum) := fun t => do
  expected (← take [.word "calls"] (← compare t))

def bagName : Reader Text := fun t => do
  let (s,t) ← text (← take [.comma] t)
  return (s,← take [.rp,.semi] t)

def names : Reader (Text × Text) := fun t => do
  let t ← take [.word "TemporalHelpers",.dot,.word "observeMethod",.lp,.word "calls",
    .comma,.word "originalIter",.comma,.str (GeneratorMeta.ascii "return")] t
  let (callName,t) ← bagName t
  let (readName,t) ← bagName (← take [.word "originalIter"] (← observer t))
  return ((readName,callName),t)

def plain (t : Tokens) : Option Program := do
  let (o,t) ← result (← start (← observer (← calls t)))
  let (label,t) ← bagName (← finish t)
  let (a,t) ← log (← wrapping t)
  let (b,[]) ← log (← take [.semi] (← callReturn t)) | none
  return ⟨⟨o,.fresh,label,none⟩,.valid a b false⟩

def same (t : Tokens) : Option Program := do
  let (o,t) ← result (← take [.word "const",.word "expectedIteratorResult",.eq] (← calls t))
  let t ← finish (← take [.word "expectedIteratorResult"] (← start (← target (← take [.semi] t))))
  let ((r,c),t) ← names (← take [.semi] t)
  let (a,t) ← log (← wrapping t)
  let t ← close (← take [.comma,.word "expectedIteratorResult"] (← callReturn (← checkStart t)))
  let (b,[]) ← log t | none
  return ⟨⟨o,.identity,r,some c⟩,.valid a b true⟩

def invalidCall (self : List KeyedTable.Read.Atom) (t : Tokens) : Option Tokens := do
  let t ← take [.word prototype,.dot,.word "return",.dot,.word "call",.lp]
    (← attempt "TypeError" t)
  close (← take [.rp,.semi,.rc] (← take self t))

def invalid (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word prototype,.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "Iterator",.dot,.word "from",.lp,.lc,.rc,.rp,.rp,.semi,.lc] t
  let t ← invalidCall [.lc,.rc] t
  let (o,t) ← result (← start (← target (← take [.rc,.lc] t)))
  let ((r,c),t) ← names (← calls (← take [.semi] (← finish t)))
  let (xs,t) ← log (← invalidCall [.word "iter"] t)
  let [] ← take [.rc] t | none
  return ⟨⟨o,.fresh,r,some c⟩,.invalid xs⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.plain t <|> Read.same t <|> Read.invalid t
end JsProof.Test262.IteratorObserver
