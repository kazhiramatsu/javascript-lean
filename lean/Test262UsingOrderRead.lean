import Test262UsingScopeRead
import Test262ResourceEffectSyntax

/-!
A list of two or three fresh resource literals. Initializers and index assertions are independent references, preserving binding order for comma and statement separators. Identifier positions, even those never read again, are checked throughout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

structure Program where
  async : Bool
  first : Resources.Kind
  second : Resources.Kind
  third : Option Resources.Kind
  names : List String
  lengthCheck : Option Nat
  pairs : List (Nat × String)
  deriving Lean.ToExpr, Repr

namespace Read
open AsyncFromSync (take start textToken numberToken)

def literal (n : String) (t : Tokens) : Option (Resources.Kind × Tokens) := do
  let t ← take [.word "var",.word n,.eq,.lc] t
  let a := start "async" t
  let t ← take [.lb,.word "Symbol",.dot] (a.getD t)
  let k := if a.isSome then Resources.Kind.async else .sync
  let t ← take [.word (ResourceStack.disposeSymbol k),.rb,.lp,.rp,.lc] t
  let t ← take [.word "disposed",.dot,.word "push",.lp,.word "this",.rp,.semi] t
  return (k,← take [.rc,.rc,.semi] t)

def variableRef : Tokens → Option (String × Tokens)
  | ⟨.word s,_⟩::t =>
    if ["resource1","resource2","resource3"].contains s then some (s,t) else none
  | _ => none

def binding (a : Bool) (name : String) (t : Tokens) : Option (String × Tokens) := do
  let t ← if a then start "await" t else some t
  variableRef (← take [.word name,.eq] (← start "using" t))

def many (a : Bool) (three : Bool) (t : Tokens) : Option (List String × Tokens) := do
  let (x,t) ← binding a (if three then "_1" else "r1") (← take [.lc] t)
  let yName := if three then "_2" else "r2"
  let (y,t) ← if let some t := take [.comma] t then do
      variableRef (← take [.word yName,.eq] t)
    else binding a yName (← take [.semi] t)
  let t ← take [.semi] t
  if three then
    let (z,t) ← binding a "_3" t
    return ([x,y,z],← take [.semi,.rc] t)
  return ([x,y],← take [.rc] t)

def assertion (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t

def size (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (← assertion t)
  return (n,← take [.comma,.word "disposed",.dot,.word "length",.rp,.semi] t)

def check (t : Tokens) : Option ((Nat × String) × Tokens) := do
  let (n,t) ← numberToken (← take [.word "disposed",.lb] (← assertion t))
  let (name,t) ← variableRef (← take [.rb,.comma] t)
  let t ← if let some u := take [.comma] t then do pure (← textToken u).2 else some t
  return ((n,name),← take [.rp,.semi] t)

def group (three : Bool) (t : Tokens) : Option (List (Nat × String) × Tokens) := do
  let (x,t) ← check t
  let (y,t) ← check t
  if three then
    let (z,t) ← check t
    return ([x,y,z],t)
  return ([x,y],t)

def endOf (a : Bool) (t : Tokens) := if a then take [.rc,.rp,.semi] t else some t
end Read

def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  let a := head.isSome
  let t ← AsyncFromSync.take [.word "var",.word "disposed",.eq,.lb,.rb,.semi] (head.getD t)
  let (x,t) ← Read.literal "resource1" t
  let (y,t) ← Read.literal "resource2" t
  let z := Read.literal "resource3" t
  let (names,t) ← Read.many a z.isSome ((z.map Prod.snd).getD t)
  let n := Read.size t
  let (pairs,t) ← Read.group z.isSome ((n.map Prod.snd).getD t)
  let [] ← Read.endOf a t | none
  return ⟨a,x,y,z.map Prod.fst,names,n.map Prod.fst,pairs⟩
end JsProof.Test262.UsingOrder
