import Test262IteratorIndexedRealm
import Test262IteratorPropsSyntax
import Test262ConstructorCalls

/-!
Parse the full property helper or constructor helper invocation.
The source explicitly compares the two Array iterator paths before
probing their symbol descriptor. No dynamic method expression is accepted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArrayMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe ascii)
open KeyedTable.Read (Reader take text datum)
open IteratorObjects (iteratorKey nextKey)
open IteratorIndexed (base arrayProto)
open IteratorPlan (staticRead)
open StringScripts (getter proto)
open BoxedBrand (link)
abbrev Memory := GeneratorMeta.World

abbrev Tokens := Lex.Tokens
def lexAll := IteratorIndexed.lexAll

inductive Site where
  | symbol | next | name | length
  deriving Repr, Lean.ToExpr

inductive Program where
  | property (site : Site) (expected : Probe)
  | constructor (expected : Bool)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .property .. => true
  | .constructor .. => false

namespace Read
open IteratorStream.Read (checkStart)
open IteratorFrom.Read (close)
open IteratorProps.Read (flags boolean)
open IteratorIndexed.Read (prototype wellKnown)

def array := take [.word "Array",.dot,.word "prototype"]
def bracket (t : Tokens) : Option Tokens := do wellKnown (← array t)
def verify := take [.word "verifyProperty",.lp]

def symbol (ts : Tokens) : Option Program := do
  let t ← bracket (← checkStart ts)
  let t ← close (← take [.dot,.word "values"] (← array (← take [.comma] t)))
  let t ← array (← verify t)
  let t ← take [.comma,.word "Symbol",.dot,.word "iterator",.comma,.lc] t
  return .property .symbol (← flags none t)

def next (ts : Tokens) : Option Program := do
  let t ← take [.word "ArrayIteratorProto"] (← verify (← prototype ts))
  if let some t := take [.comma,.str (ascii "next"),.comma,.lc] t then
    return .property .next (← flags none t)
  let (part,t) ← text (← take [.dot,.word "next",.comma] t)
  let site ← if part = ascii "length" then some Site.length
    else if part = ascii "name" then some Site.name else none
  let (v,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
  return .property site (← flags (some v) (← take [.comma] t))

def constructor (ts : Tokens) : Option Program := do
  let t ← bracket (← take [.word "isConstructor",.lp] (← checkStart ts))
  let (expected,t) ← boolean (← take [.rp,.comma] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,
    .arrow,.lc,.word "new"] (← close t)
  let [] ← close (← take [.lp,.rp,.semi,.rc] (← bracket t)) | none
  return .constructor expected

end Read

def parse (ts : Tokens) := Read.next ts <|> Read.symbol ts <|> Read.constructor ts
end JsProof.Test262.IteratorArrayMeta
