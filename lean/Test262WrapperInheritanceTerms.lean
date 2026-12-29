import Test262WrapperInheritanceRun

/-! A fresh-pair query evaluates the two constructions separately.
Match the property name, wrapper family, and prototype on both sides. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.WrapperInheritance
open BoundInvocation (Input Reader)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open Assignments (ascii)

abbrev lexAll := BoundInvocation.lexAll

def wrapper : String → Option Wrapper
  | "Boolean" => some .boolean
  | "Number" => some .numeric
  | _ => none

def argument : Reader (Option Nat)
  | .rp :: tail => some (none,tail)
  | .number n :: .rp :: tail => some (some n,tail)
  | _ => none

def freshPair (holder : String) (ts : Input) : Option Program := do
  let w ← wrapper holder
  let (a,body) ← argument ts
  let .str k :: .rp :: .comma :: .word own :: rest ← consume
    [.rp,.dot,.word "hasOwnProperty",.lp] body | none
  let start ← consume [.word "assert",.dot,.word "sameValue",.lp,.lp,
    .word "new",.word holder,.lp] (← finish rest)
  let (b,.rp :: .dot :: .word method :: tail) ← argument start | none
  guard (k == ascii method && (target w method).isSome)
  let [] ← finish (← consume [.comma,.word holder,.dot,.word "prototype",.dot,.word method] tail)
    | none
  return ⟨w,.freshPair a b method (← bool own)⟩

def directScript (ts : Input) : Option Program := do
  let .word name :: .lp :: args ← consume [.dot,.word "getPrototypeOf",.lp,.word "new"] ts | none
  let (n,body) ← argument args
  let [] ← finish (← consume [.rp,.comma,.word name,.dot,.word "prototype"] body) | none
  return ⟨← wrapper name,.direct n⟩

def constructorKey (holder : String) (name : Values.Text) (ts : Input) : Option Program := do
  let w ← wrapper holder
  guard (name == ascii "prototype" || name == ascii "length")
  match ← finish ts with
  | [] => return ⟨w,.constructorKey name none⟩
  | more =>
    guard (name == ascii "length")
    let .number n :: rest ← consume [.word "assert",.dot,.word "sameValue",.lp,
      .word holder,.dot,.word "length",.comma] more | none
    let [] ← finish rest | none
    return ⟨w,.constructorKey name (some n)⟩

end JsProof.Test262.WrapperInheritance
