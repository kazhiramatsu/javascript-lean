import Test262GeneratorArityFormals
import Test262KeyedScan

/-!
Parse parameter lists independently from function bodies. Keep a
single trailing rest, require balanced delimiters, reject duplicate
bound names across the whole non-simple parameter list, and require
the arrow and async line restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorArity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (FunctionValue State Request Path Member Label Command Transition ascii number)
open Defaults (Formal)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (Reader take word datum text label)

def name : Reader String := fun t => do
  let (id,t) ← word t
  guard (Realm.scriptIdentifier id)
  return (id,t)

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ 64); return (n,t)
  | _ => none

def tight : Tokens → Option Tokens
  | t@(⟨_,_,false⟩::_) => some t
  | _ => none

def asyncPrefix : Reader Bool := fun t => do
  if let some tail := take [.word "async"] t then return (true,← tight tail)
  else return (false,t)

def patternNames (stop : KeyedTable.Read.Atom) : Nat → Reader (List String)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← name t
    if let some rest := take [stop] t then return ([x],rest)
    let (xs,t) ← patternNames stop n (← take [.comma] t)
    return (x::xs,t)

def pattern : Reader Pattern := fun t => do
  if let some t := take [.lb] t then
    let (xs,t) ← patternNames .rb 32 t
    return (.array xs,t)
  if let some t := take [.lc] t then
    let (xs,t) ← patternNames .rc 32 t
    return (.object xs,t)
  let (x,t) ← name t
  return (.single x,t)

def ordinary : Reader Formal := fun t => do
  let (x,t) ← name t
  if let some t := take [.eq] t then
    let (n,t) ← nat t
    return (⟨x,some (.atom (.constant (.num n)))⟩,t)
  return (⟨x,none⟩,t)

def parameters : Nat → Reader Formals
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return (⟨[],none⟩,t)
    if let some t := take [.word "..."] t then
      let (r,t) ← pattern t
      return (⟨[],some r⟩,← take [.rp] t)
    let (first,t) ← ordinary t
    if let some t := take [.rp] t then return (⟨[first],none⟩,t)
    let (rest,t) ← parameters n (← take [.comma] t)
    return (⟨first::rest.ordinary,rest.rest⟩,t)

def formals : Reader Formals := fun t => do
  let (ps,t) ← parameters 33 (← take [.lp] t)
  guard ps.valid
  return (ps,t)

def starred : Reader Kind := fun t => do
  if let some t := take [.word "*"] t then return (.generator,t)
  return (.function,t)

def lambda : Reader Signature := fun t => do
  let (a,t) ← asyncPrefix t
  if let some t := take [.word "function"] t then
    let (k,t) ← starred t
    let explicit := name t
    let (ps,t) ← formals ((explicit.map Prod.snd).getD t)
    return (⟨k,a,explicit.map Prod.fst,ps⟩,← take [.lc,.rc] t)
  let (ps,t) ← if let some (x,t) := name t then
    some (Formals.mk [⟨x,none⟩] none,t) else formals t
  return (⟨.arrow,a,none,ps⟩,← take [.arrow,.lc,.rc] (← tight t))

theorem separated (kind pos rest) : tight (⟨kind,pos,true⟩::rest) = none := rfl
end Read
end JsProof.Test262.GeneratorArity
