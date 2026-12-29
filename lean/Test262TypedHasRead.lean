import Test262TypedHasProxy

/-!
Parse the exact initialization, factory variant and ordered has keys.
Do not use messages or the path to recover actual argument values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built factories tracks)
open TypedArrayIndex (Snapshot Classified)
open Proxies
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedWindow (Roster roster)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  proxy : Bool
  expected : List Bool
  deriving Repr, Lean.ToExpr

namespace Read
open TypedCallback.Read (raises simple)

def sharedStart : Parts := [.word "TypedArray",.dot,.word "prototype"]

def inheritedStart : Parts :=
  sharedStart ++ [.dot,.word "foo",.eq,.decimal 42,.semi] ++
  sharedStart ++ [.lb,.decimal 42,.rb,.eq,.word "true",.semi]

def proxyStart : Parts := binding "handler" ++ [.lc,.word "has",.colon] ++ simple ++
  [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] ++
  binding "proxy" ++ [.word "new",.word "Proxy",.lp] ++ sharedStart ++
  [.comma,.word "handler",.rp,.semi]

def sample : Parts := binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",
  .lp,.decimal 1,.rp,.rp,.semi]

def install : Parts := [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "sample",
  .comma,.word "proxy",.rp,.semi]

def write : Parts := [.word "TA",.dot,.word "prototype",.dot,.word "bar",.eq,.decimal 42,.semi]

def query (arg : KeyedTable.Read.Atom) : Parts :=
  [.word "Reflect",.dot,.word "has",.lp,.word "sample",.comma,arg,.rp]

def test (arg : KeyedTable.Read.Atom) : Reader Bool := fun t => do
  let t ← take (same ++ query arg ++ [.comma]) t
  if let some t := take [.word "true"] t then return (true,← finish t)
  return (false,← finish (← take [.word "false"] t))

def expectThrow : Parts := raises "Test262Error" ++ query (.str (ascii "foo")) ++
  [.semi,.rc,.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "sample",
    .comma,.str (ascii "foo"),.comma,.lc,.word "value",.colon,.decimal 42,.rc,.rp,.semi]

def body (proxy : Bool) : Reader (List Bool) := fun t => do
  if proxy then
    let (a,t) ← test (.decimal 0) (← take install t)
    let (b,t) ← test (.decimal 1) t
    let (c,t) ← test (.str (ascii "foo")) (← take expectThrow t)
    return ([a,b,c],t)
  let (a,t) ← test (.str (ascii "subarray")) (← take write t)
  let (b,t) ← test (.str (ascii "foo")) t
  let (c,t) ← test (.str (ascii "bar")) t
  let (d,t) ← test (.str (ascii "baz")) t
  let (e,t) ← test (.str (ascii "42")) t
  return ([a,b,c,d,e],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (proxy,t) ← match take Read.proxyStart t with
    | some t => some (true,t)
    | none => (take Read.inheritedStart t).map (fun t => (false,t))
  let (k,t) ← family t
  let (expected,t) ← Read.body proxy (← take Read.sample t)
  let [] ← TypedSpecies.Read.endAll t | none
  return ⟨k,proxy,expected⟩
end JsProof.Test262.TypedHas
