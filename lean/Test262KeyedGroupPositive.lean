import Test262KeyedGroupCallbacks

/-!
Read every assertion independently of the callback. Require each
observed name to refer to its actual binding. Dot and bracket access
on the object result are distinct from Map.get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)

namespace Read
open KeyedTable.Read (Reader take word datum items text label endStmt)

def mapGet (obj : Option String) : Reader Check := fun t => do
  if let some t := take [.word "Array",.dot,.word "from",.lp,.word "map",.dot,.word "keys",
      .lp,.rp,.rp,.comma] t then
    let (vs,t) ← array obj t
    return (.keys vs,t)
  let (k,t) ← expr obj (← take [.word "map",.dot,.word "get",.lp] t)
  let (vs,t) ← array obj (← take [.rp,.comma] t)
  return (.items k vs,t)

def objectKeys (t : Tokens) :=
  take [.word "Object",.dot,.word "keys",.lp,.word "obj",.rp] t

def propName : Reader Text := fun t => do
  if let some t := take [.dot] t then
    let (x,t) ← word t
    guard (identifier x)
    return (GeneratorMeta.ascii x,t)
  let (x,t) ← text (← take [.lb] t)
  return (x,← take [.rb] t)

def objectGet (obj : Option String) : Reader Check := fun t => do
  if let some t := objectKeys t then
    let (vs,t) ← array obj (← take [.comma] t)
    return (.keys vs,t)
  let (k,t) ← propName (← take [.word "obj"] t)
  let (vs,t) ← array obj (← take [.comma] t)
  return (.items (.literal (.text k)) vs,t)

def name : Mode → String
  | .property => "obj"
  | .collection => "map"

def observation (m : Mode) (obj src : Option String) (counting bound : Bool) :
    Reader Check := fun t => do
  if let some u := check t then
    if let some u := take [.word "calls"] u then
      guard counting
      let (v,u) ← result u
      return (.calls v,u)
    guard bound
    if m = .property then
      if let some u := objectKeys u then
        let (v,u) ← result (← take [.dot,.word "length"] u)
        return (.size v,u)
      if let some u := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "obj",.rp] u then
        let (v,u) ← result u
        return (.prototype v,u)
      let (v,u) ← result (← take [.word "obj",.dot,.word "hasOwnProperty"] u)
      return (.inherited v,u)
    if let some u := take [.word "map",.word "instanceof",.word "Map"] u then
      let (v,u) ← result u
      return (.instance v,u)
    let (v,u) ← result (← take [.word "map",.dot,.word "size"] u)
    return (.size v,u)
  guard bound
  if let some u := take [.word "assert",.dot,.word "notSameValue",.lp] t then
    let some x := src | none
    let u ← take [.word x,.comma,.word (name m)] u
    return (.distinct,← take [.semi] (← label u))
  let u ← take [.word "assert",.dot,.word "compareArray",.lp] t
  let (test,u) ← (if m = .property then objectGet obj else mapGet obj) u
  return (test,← take [.semi] (← label u))

def many (read : Reader α) : Nat → Tokens → Option (List α)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← read t
    return x::(← many read n t)

def arguments (obj : Option String) : Option (String × Source) → Reader Source
  | none => literal obj
  | some (x,value) => fun t => do return (value,← take [.word x] t)

def positive (t : Tokens) : Option Program := do
  let (first,t) ← zero t
  let (obj,t) ← coercer first t
  let who := obj.map Prod.fst
  let (src,t) ← declared who t
  let (second,t) ← zero t
  guard (!(first && second))
  let count := first || second
  let bound := match t with
    | ⟨.word d,_,_⟩::⟨.word x,_,_⟩::⟨.gt,_,_⟩::t =>
      if d == "var" || d == "const" then some (x,t) else none
    | _ => none
  let (m,t) ← mode ((bound.map Prod.snd).getD t)
  guard (bound.all fun x => decide (x.1 = name m))
  let (source,t) ← arguments who src t
  let (cb,t) ← callback who (src.map Prod.fst) count (← take [.comma] t)
  let read := observation m who (src.map Prod.fst) count bound.isSome
  let checks ← many read 32 (← take [.rp,.semi] t)
  guard (!checks.isEmpty)
  return ⟨[⟨m,source,cb,obj.map Prod.snd,none,checks⟩]⟩
end Read
end JsProof.Test262.KeyedGroup
