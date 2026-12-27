import Test262KeyedGroupSyntax

/-!
Read callbacks as functions with explicit lexical bindings. Counter
names, captured object names, source variable names and parameter names
are disjoint. A postfix line break is rejected by the scanner.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)

namespace Read
open KeyedTable.Read (Reader take word datum items text label endStmt)

def branch : Reader (Datum × Datum) := fun t => do
  let (a,t) ← datum (← take [.word "?"] t)
  let (b,t) ← datum (← take [.colon] t)
  return ((a,b),← close t)

def unary (x : String) : Reader Body := fun t => do
  let t ← take [.word "return",.word x] t
  if let some t := close t then return (.identity,t)
  if let some t := take [.dot,.word "length"] t then return (.length,← close t)
  if let ⟨.logical .coalesce,_,_⟩::t := t then
    let (s,t) ← text t
    let ((a,b),t) ← branch t
    return (.less s a b,t)
  let ⟨.equal true false,_,_⟩::t ← take [.word "%",.decimal 2] t | none
  let ((a,b),t) ← branch (← take [.decimal 0] t)
  return (.parity a b,t)

def badKey (t : Tokens) : Option Tokens := do
  let t ← take [.word "return",.lc,.word "toString"] t
  let t := (take [.colon,.word "function"] t).getD t
  let t ← thrown (← take [.lp,.rp,.lc] t)
  close (← take [.rc] t)

def noParams (obj : Option String) (counting : Bool) : Reader Body := fun t => do
  if let some t := thrown t then return (.fail,t)
  if let some t := badKey t then return (.badKey,t)
  if let some t := count "calls" t then
    guard counting
    let (d,t) ← result (← take [.word "this"] (← check t))
    let (r,t) ← constant t
    return (.inspectThis d r,t)
  let (r,t) ← expr obj (← take [.word "return"] t)
  return (.constant r,← close t)

def both (arr : String) : Reader Body := fun t => do
  let t ← count "calls" t
  let t ← check t
  let t ← take [.word "n",.comma,.word arr,.lb,.word "i",.rb] t
  let t ← check (← take [.semi] (← label t))
  let (d,t) ← result (← take [.word "arguments",.dot,.word "length"] t)
  let (r,t) ← constant t
  return (.inspectArgs d r,t)

def callback (obj src : Option String) (counting : Bool) : Reader Body := fun t => do
  let t ← take [.word "function",.lp] t
  if let some t := take [.rp,.lc] t then return ← noParams obj counting t
  if let some t := take [.word "n",.comma,.word "i",.rp,.lc] t then
    guard counting
    let some arr := src | none
    return ← both arr t
  let (x,t) ← word t
  guard (["i","v","char"].contains x)
  unary x (← take [.rp,.lc] t)

def zero : Reader Bool := fun t => do
  let some (x,u) := word t | return (false,t)
  if !(x == "let" || x == "var") then return (false,t)
  let some u := take [.word "calls",.eq,.decimal 0,.semi] u | return (false,t)
  return (true,u)

def coercer (counting : Bool) : Reader (Option (String × Coercer)) := fun t => do
  let some (d,u) := word t | return (none,t)
  if !(d == "const" || d == "var") then return (none,t)
  let some (x,u) := word u | return (none,t)
  if !(x == "key" || x == "stringable") then return (none,t)
  let u ← take [.eq,.lc,.word "toString",.colon,.word "function"] u
  let u ← take [.lp,.rp,.lc] ((take [.word "toString"] u).getD u)
  let bump := count "calls" u
  guard (!bump.isSome || counting)
  let (v,u) ← constant (bump.getD u)
  return (some (x,⟨bump.isSome,v⟩),← endStmt (← take [.rc] u))

def declared (obj : Option String) : Reader (Option (String × Source)) := fun t => do
  let some u := take [.word "const"] t | return (none,t)
  let (x,u) ← word u
  if !(["arr","array","string","original"].contains x) then return (none,t)
  let (literal,u) ← literal obj (← take [.eq] u)
  return (some (x,literal),← take [.semi] u)

end Read
end JsProof.Test262.KeyedGroup
