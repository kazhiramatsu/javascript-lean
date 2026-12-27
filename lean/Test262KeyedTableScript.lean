import Test262KeyedTableRead

/-!
Every statement and argument must parse. An unconsumed expression may
end at EOF, before an enclosing brace or at a line break followed by a
new word-starting statement. In particular no implicit semicolon is
inserted before ".", "(", "[" or any operator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

namespace Read

def label (t : Tokens) : Option Tokens := do
  if let some t := take [.rp] t then return t
  let (_,t) ← text (← take [.comma] t)
  take [.rp] t

def same (equal : Bool) : Reader Command := fun t => do
  let (left,t) ← expr t
  let (right,t) ← expr (← take [.comma] t)
  return (.same equal left right,← label t)

def belongs : Reader Command := fun t => do
  let (x,t) ← name t
  let (b,t) ← kind (← take [.word "instanceof"] t)
  return (.belongs x b,← label t)

def raises : Reader Command := fun t => do
  let t ← take [.word "TypeError",.comma,.word "function",.lp,.rp,.lc] t
  let (e,t) ← effect t
  let t ← take [.semi,.rc] t <|> take [.rc] t
  return (.raises e,← label t)

def assertion : Reader Command := fun t => do
  if let some t := take [.dot,.word "sameValue",.lp] t then same true t
  else if let some t := take [.dot,.word "notSameValue",.lp] t then same false t
  else if let some t := take [.dot,.word "throws",.lp] t then raises t
  else
    let t ← take [.lp] t
    if let some result := belongs t then return result
    let negated := take [.bang] t
    let (e,t) ← expr (negated.getD t)
    return (.truth negated.isNone e,← label t)

def binding (b : Binding) : Reader Command := fun t => do
  let (x,t) ← name t
  let (e,t) ← expr (← take [.eq] t)
  return (.bind b x e,t)

def ordinary : Reader Command := fun t => do
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "var"] t then return ← binding .mutableVar t
  if let some t := take [.word "const"] t then return ← binding .constant t
  if let some result := binding .update t then return result
  let (e,t) ← effect t
  return (.run e,t)

def endStmt : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_,_⟩::ts => some ts
  | t@(⟨.word _,_,true⟩::_) => some t
  | _ => none

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← ordinary t
    return cmd::(← commands n (← endStmt t))

def derived : Reader Derived := fun t => do
  let (x,t) ← className (← take [.word "class"] t)
  let (b,t) ← kind (← take [.word "extends"] t)
  return (⟨x,b⟩,← take [.lc,.rc] t)

end Read

def parse (t : Tokens) : Option Program := do
  let cls := Read.derived t
  let xs ← Read.commands 128 ((cls.map Prod.snd).getD t)
  guard (xs.any Command.observes)
  return ⟨cls.map Prod.fst,xs⟩
end JsProof.Test262.KeyedTable
