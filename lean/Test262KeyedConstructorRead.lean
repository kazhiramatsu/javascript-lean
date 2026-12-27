import Test262KeyedConstructorSyntax

/-!
Bind all iterator, payload and counter references. The single named
exception class cannot be used without its declaration. A bare object
has no iterator and is distinguished from an explicit undefined method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

namespace Read
open KeyedTable.Read (Reader take endStmt label kind)

def patched (user : Bool) : Reader (Option (Brand × ErrorName)) := fun t => do
  let some (b,u) := kind t | return (none,t)
  let u ← take [.dot,.word "prototype",.dot,.word (KeyedTable.adder b).label,
    .eq,.word "function",.lp,.rp,.lc] u
  let (e,u) ← thrown user u
  return (some (b,e),← endStmt u)

def iterator (counter dyn pair user : Bool) : Reader Factory := fun t => do
  let t ← take [.word "iterable",.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .eq,.word "function",.lp,.rp,.lc,.word "return",.lc,
    .word "next",.colon,.word "function",.lp,.rp,.lc] t
  let (body,t) ← nextBody user pair dyn t
  let (on,t) ← onReturn user counter t
  return (.custom body on,← take [.rc,.semi,.rc,.semi] t)

structure Names where
  counter : Bool := false
  dynamic : Bool := false
  user : Bool := false
  blank : Bool := false

def setup : Reader (Names × Setup) := fun t => do
  if (take [.word "assert"] t).isSome then
    return (({blank := true},⟨.blank,none,none⟩),t)
  let counter := take [.word "var",.word "count",.eq,.decimal 0,.semi] t
  let t := counter.getD t
  let item := declared t
  let t := (item.map Prod.snd).getD t
  let dyn := take [.word "var",.word "nextItem",.semi] t
  let t ← take [.word "var",.word "iterable",.eq,.lc] (dyn.getD t)
  if let some u := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,
      .colon,.word "undefined",.rc,.semi] t then
    guard (counter.isNone && item.isNone && dyn.isNone)
    return (({},⟨.undefined,none,none⟩),u)
  let t ← take [.rc,.semi] t
  let user := take [.word "function",.word "MyError",.lp,.rp,.lc,.rc] t
  let t := match user with
    | some u => (take [.semi] u).getD u
    | none => t
  let (source,t) ← iterator counter.isSome dyn.isSome item.isSome user.isSome t
  let (patch,t) ← patched user.isSome t
  return ((⟨counter.isSome,dyn.isSome,user.isSome,false⟩,
    ⟨source,item.map Prod.fst,patch⟩),t)

def payload (n : Names) : Reader (Option Leaf) := fun t => do
  if !n.dynamic then return (none,t)
  let (x,t) ← mutableLeaf (← take [.word "nextItem",.eq] t)
  return (some x,← take [.semi] t)

def observe (n : Names) : Reader (Option Nat) := fun t => do
  let some u := take [.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] t
    | return (none,t)
  guard n.counter
  let ⟨.decimal i,_,_⟩::u := u | none
  guard (decide (i < 100))
  return (some i,← endStmt (← label u))

def exercise (n : Names) : Reader Exercise := fun t => do
  let (arg,t) ← payload n t
  let (e,t) ← errorName n.user (← take [.word "assert",.dot,.word "throws",.lp] t)
  let (b,t) ← kind (← take [.comma,.word "function",.lp,.rp,.lc,.word "new"] t)
  let t ← if n.blank then take [.lp,.lc,.rc,.rp] t else take [.lp,.word "iterable",.rp] t
  let (count,t) ← observe n (← endStmt (← label (← take [.semi,.rc] t)))
  return (⟨arg,b,e,count⟩,t)

def body (n : Names) : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (e,t) ← exercise n t
    return .test e::(← body n k t)
end Read

def parse (t : Tokens) : Option Program := do
  let ((names,setup),t) ← Read.setup t
  let xs ← Read.body names 24 t
  guard (!xs.isEmpty)
  return ⟨.begin setup::xs⟩
end JsProof.Test262.KeyedConstructor
