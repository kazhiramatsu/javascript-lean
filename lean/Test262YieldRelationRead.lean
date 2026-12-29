import Test262YieldRelationTrace
import Test262KeyedScan

/-!
A sequence of membership assignments. Parse each operand of in
inside yield, retaining the star on that occurrence. Each assertion
is in the evaluated program including the read of the outer binding.
The two keys are isolated from unmodeled Object.prototype properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (take text word datum label Reader)

def tight : Tokens → Option Tokens
  | t@(⟨_,_,false⟩::_) => some t
  | _ => none

def install (t : Tokens) : Option Tokens := do
  let t ← take [.word "Boolean",.dot,.word "prototype",.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.eq,.word "function",.word "*",.lp,.rp,.lc,.word "yield"] t
  take [.word "this",.dot,.word "valueOf",.lp,.rp,.semi,.rc,.semi] (← tight t)

def prepare : Reader Bool := fun t => do
  let t ← take [.word "var",.word "obj",.eq,.word "Object",.dot,.word "create",.lp] t
  let (inherited,t) ← if let some u := take [.word "null"] t then some (false,u)
    else do pure (true,← take [.lc,.word "hit",.colon,.word "true",.rc] t)
  let t ← take [.rp,.semi,.word "var",.word "iter",.comma,.word "iterResult",
    .comma,.word "value",.semi] t
  let t ← if inherited then install t else some t
  return (inherited,← take [.word "function",.word "*",.word "g",.lp,.rp,.lc] t)

def name (x : Text) : Option Name :=
  if x = ascii "hit" then some .hit
  else if x = ascii "miss" then some .miss
  else none

def operand : Reader Operand := fun t => do
  let t ← tight (← take [.word "value",.eq,.word "yield"] t)
  let star := take [.word "*"] t
  let (x,t) ← text (star.getD t)
  return (⟨star.isSome,← name x⟩,← take [.word "in",.word "obj",.semi] t)

def body : Nat → Reader (List Operand)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (e,t) ← operand t
    let (es,t) ← body n t
    return (e::es,t)

def ready (inherited : Bool) (t : Tokens) : Option Tokens := do
  let t ← if inherited then some t
    else take [.word "obj",.dot,.word "hit",.eq,.word "true",.semi] t
  take [.word "iter",.eq,.word "g",.lp,.rp,.semi] t

def check (field : Option String) : Reader V := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← match field with
    | none => take [.word "value"] t
    | some x => take [.word "iterResult",.dot,.word x] t
  let (d,t) ← datum (← take [.comma] t)
  return (.primitive d,← take [.semi] (← label t))

def command : Reader Step := fun t => do
  let t ← take [.word "iterResult",.eq,.word "iter",.dot,.word "next",.lp] t
  let (arg,t) ← datum t
  let (done,t) ← check (some "done") (← take [.rp,.semi] t)
  let (value,t) ← check (some "value") t
  let (assigned,t) ← check none t
  return (⟨arg,⟨done,value,assigned⟩⟩,t)

def commands : Nat → Tokens → Option (List Step)
  | 0,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    return x::(← commands n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (inherited,t) ← Read.prepare ts
  let (xs,t) ← Read.body ts.length t
  guard (!xs.isEmpty)
  let cmds ← Read.commands (xs.length+1) (← Read.ready inherited t)
  return ⟨inherited,xs,cmds⟩
end JsProof.Test262.YieldRelation
