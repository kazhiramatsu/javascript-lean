import Test262ArrayOfMethods

/-!
A negative assertion carries the error named by the script, independently
of any exception the constructor, proxy or length setter might produce.
Only a terminal assertion at end of input may omit its semicolon.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)

namespace Read

def assertionEnd (t : Tokens) : Option Tokens := do
  let t ← match take [.comma] t with
    | none => some t
    | some u => do
      let (_,rest) ← text u
      return rest
  let t ← take [.rp] t
  if t.isEmpty then return []
  take [.semi] t

def error : Reader IteratorCopy.Error
  | ⟨.word "TypeError",_,_⟩::t => some (.typeError,t)
  | ⟨.word "Test262Error",_,_⟩::t => some (.testError,t)
  | _ => none

def throws (x : String) (builder : Builder) : Reader Trial := fun t => do
  let (expected,t) ← error (← take [.word "assert",.dot,.word "throws",.lp] t)
  let (xs,t) ← applied x (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (⟨builder,xs,.throws expected,false⟩,← assertionEnd (← take [.semi,.rc] t))

def refuses : Reader Builder := fun t => do
  if let some t := raise t then return (.throwStart,t)
  if let some t := take (setter ++ [.rp,.lc]) t then
    return (.throwLength,← take [.rc,.rc,.rp,.semi] (← raise t))
  let ⟨.word "new",_,false⟩::t ← take [.word "return"] t | none
  let t ← take [.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "defineProperty",.colon,
    .word "function",.lp,.rp,.lc] t
  return (.throwIndex,← take [.rc,.rc,.rp,.semi] (← raise t))

def abrupt (t : Tokens) : Option Program := do
  let (c,t) ← refuses (← take (start "T") t)
  let (call,[]) ← throws "T" c (← take [.rc] t) | none
  return ⟨[call]⟩

def locked (t : Tokens) : Option Program := do
  let t ← take (start "T1" ++ [.word "Object",.dot,.word "preventExtensions",.lp,
    .word "this",.rp,.semi,.rc]) t
  let (a,t) ← throws "T1" .sealed t
  let t ← take (start "T2" ++ define ++ [.word "this",.comma,.decimal 0,.comma,.lc,
    .word "configurable",.colon,.word "false",.comma,.word "writable",.colon,.word "true",
    .comma,.word "enumerable",.colon,.word "true",.rc,.rp,.semi,.rc]) t
  let (b,[]) ← throws "T2" .fixed t | none
  return ⟨[a,b]⟩

def nonempty (calls : Option (List Trial)) : Option Program := do
  let xs ← calls
  guard (!xs.isEmpty)
  return ⟨xs⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.nonempty (Read.arrays [] 7 t) <|> Read.nonempty (Read.returns true 7 t) <|>
  Read.nonempty (Read.counting t) <|> Read.custom t <|> Read.record t <|>
  Read.inheritedBoth t <|> Read.replace t <|> Read.abrupt t <|> Read.locked t
end JsProof.Test262.ArrayOf
