import Test262ClassDynamicSyntax

/-!
The only ambient Function reference is the ordinary intrinsic. The
generator constructor expression is parsed as a prototype lookup on an
anonymous generator function. Class bindings and variable reads must agree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

namespace Read
open GeneratorMeta.Read (take word)

def discover := take [.word "var",.word "GeneratorFunction",.eq,.word "Object",.dot,
  .word "getPrototypeOf",.lp,.word "function",.star,.lp,.rp,.lc,.rc,.rp,.dot,
  .word "constructor",.semi]

def explicit (t : Tokens) : Option Program := do
  let [] ← take [.word "class",.word "GFn1",.word "extends",.word "GeneratorFunction",.lc,
    .word "constructor",.lp,.rp,.lc,.rc,.rc,
    .word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "new",.word "GFn1",.lp,.rp,.semi,.rc,.rp,.semi,
    .word "class",.word "GFn2",.word "extends",.word "GeneratorFunction",.lc,
    .word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,.semi,.rc,.rc,
    .word "var",.word "fn",.eq,.word "new",.word "GFn2",.lp,.rp,.semi,
    .word "assert",.lp,.word "fn",.word "instanceof",.word "GeneratorFunction",.rp,.semi] t
    | none
  return ⟨.generator,"GFn2",[],.instanceOf⟩

def ordinary (family : Family) (t : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "class"] t)
  guard (["Fn","GFn","Gfn"].contains x)
  let parent := if family = .generator then "GeneratorFunction" else "Function"
  let (f,t) ← word (← take [.word "extends",.word parent,.lc,.rc,.word "var"] t)
  guard (["fn","gfn"].contains f)
  let (args,t) ← arguments 5 (← take [.eq,.word "new",.word x,.lp] t)
  let t ← take [.semi] t
  if let some (k,q,[]) := verify f t then
    guard (decide (k = GeneratorMeta.ascii "length" ∨ k = GeneratorMeta.ascii "name"))
    return ⟨family,x,args,.property k q⟩
  if family = .generator then
    let check ← prototype f t <|> steps f t
    return ⟨family,x,args,check⟩
  return ⟨family,x,args,← call f t⟩
end Read

def parse (t : Tokens) : Option Program :=
  match Read.discover t with
  | some t => Read.explicit t <|> Read.ordinary .generator t
  | none => Read.ordinary .ordinary t
end JsProof.Test262.ClassDynamic
