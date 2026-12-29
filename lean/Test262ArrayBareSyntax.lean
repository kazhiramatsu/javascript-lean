import Test262KeyedScan
import Test262SymbolIdentity
import ObjectArrayBareCalls

/-!
Named intrinsics and local operands. Object IDs 1 to 3 are the
callback and two argument objects. Array.prototype[Symbol.iterator]
and Array.prototype.values share an intrinsic identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open Objects.ArrayBare (Site Method)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := KeyedScan.lexAll

def guards := [key "constructor",Assign.lengthKey,key "0",
  .symbol Symbols.Constant.isConcatSpreadable.id,.symbol Symbols.Constant.species.id]

def resolve : String → Option (Nat × Method)
  | "concat" => some (10,.concat)
  | "copyWithin" => some (11,.range .copyWithin)
  | "entries" => some (12,.iterator .entry)
  | "every" => some (13,.callback .every)
  | "fill" => some (14,.range .fill)
  | "filter" => some (15,.callback .filter)
  | "find" => some (16,.callback .find)
  | "findIndex" => some (17,.callback .findIndex)
  | "flat" => some (18,.flat false)
  | "flatMap" => some (19,.flat true)
  | "forEach" => some (20,.callback .forEach)
  | "includes" => some (21,.search .includes)
  | "indexOf" => some (22,.search .indexOf)
  | "join" => some (23,.join)
  | "keys" => some (24,.iterator .key)
  | "lastIndexOf" => some (25,.search .lastIndexOf)
  | "map" => some (26,.callback .map)
  | "pop" => some (27,.update (.ends .pop))
  | "push" => some (28,.update (.ends .push))
  | "reduce" => some (29,.callback .reduce)
  | "reduceRight" => some (30,.callback .reduceRight)
  | "reverse" => some (31,.range .reverse)
  | "shift" => some (32,.update (.ends .shift))
  | "slice" => some (33,.update (.cut .slice))
  | "some" => some (34,.callback .someOf)
  | "sort" => some (35,.sort .sort)
  | "splice" => some (36,.update (.cut .splice))
  | "toLocaleString" => some (37,.locale)
  | "toString" => some (38,.stringify)
  | "unshift" => some (39,.update (.ends .unshift))
  | "values" => some (40,.iterator .value)
  | "iterator" => some (40,.iterator .value)
  | _ => none

theorem shared : resolve "values" = resolve "iterator" := rfl

inductive Piece where
  | globalGuard | callback | index | separator
  | use (s : Site)
  deriving Repr, Lean.ToExpr

structure Program where
  sites : List Site
  deriving Repr, Lean.ToExpr

namespace Read

def abort : Parts := [.word "throw",.word "new",.word "Test262Error",.lp]

def poisoned (withKey : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take abort ts
  let t ← if withKey then take [.word "String",.lp,.word "key",.rp,.plus] t else some t
  let (_,t) ← text t
  take [.rp,.semi,.rc] t

def guarded (t : Tokens) : Option Piece := do
  let t ← take [.lb,.str (ascii "constructor"),.comma,.str (ascii "length"),.comma,
    .str (ascii "0"),.comma] t
  let t ← take [.word "Symbol",.dot,.word "isConcatSpreadable",.comma,
    .word "Symbol",.dot,.word "species",.rb] t
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp,.word "key",.rp,.lc] t
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,
    .word "key",.comma,.lc] t
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let [] ← take [.comma,.rc,.rp,.semi,.rc,.comma,.word "this",.rp,.semi] (← poisoned true t) | none
  return .globalGuard

def callback (t : Tokens) : Option Piece := do
  let [] ← poisoned false (← take [.word "function",.word "callback",.lp,.rp,.lc] t) | none
  return .callback

def argument (name prop : String) (piece : Piece) (t : Tokens) : Option Piece := do
  let t ← take [.word "var",.word name,.eq,.lc,.word "get",.word prop,.lp,.rp,.lc] t
  let [] ← take [.comma,.rc,.semi] (← poisoned false t) | none
  return piece

def atom : Reader V
  | ⟨.decimal 0,_,_⟩::t => some (.primitive (.number .posZero),t)
  | ⟨.word "callback",_,_⟩::t => some (.object 1,t)
  | ⟨.word "index",_,_⟩::t => some (.object 2,t)
  | ⟨.word "separator",_,_⟩::t => some (.object 3,t)
  | _ => none

def args : Nat → Reader (List V)
  | 0,t => do return ([],← take [.rp] t)
  | n+1,t => do
    if let some rest := take [.rp] t then return ([],rest)
    let (v,t) ← atom t
    if let some rest := take [.rp] t then return ([v],rest)
    let (tail,t) ← args n (← take [.comma] t)
    return (v::tail,t)
end Read
end JsProof.Test262.ArrayBare
