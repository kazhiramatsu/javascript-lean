import Test262ArrayConcatItemsSyntax

/-!
Parse every assertion and the optional second comparison after
redefining the arguments length. Changing a mapped arguments object
length does not truncate the indexed data.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)

namespace Read

def tail (t : Tokens) : Option Tail := do
  if let some t := take (raises "Test262Error") t then
    let [] ← endRaises (← take (concat ++ [.comma,.word "args",.rp]) (← returned t)) | none
    return .thrown
  let (first,t) ← check t
  if t.isEmpty then return .compare first none
  let (n,t) ← small (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "args",
    .comma,.str (ascii "length"),.comma,.lc,.word "value",.colon] t)
  let (second,[]) ← check (← take [.rc,.rp,.semi] t) | none
  return .compare first (some (n,second))

end Read

def parse (t : Tokens) : Option Program := do
  let (names,t) ← Read.names 12 (← take (binding "args" ++ [.lp,.word "function",.lp]) t)
  let (directive,t) ← Read.strict (← take [.lc] t)
  guard (!(duplicate names && directive))
  let (xs,t) ← Read.values .rp 13 (← take [.word "arguments",.semi,.rc,.rp,.lp] (← returned t))
  let (edit,t) ← Read.change (← take [.semi] t)
  let suffix ← Read.tail (← take Read.spread t)
  return ⟨names,directive,xs,edit,suffix⟩

def Program.profile (p : Program) : Option Profile :=
  match p.tail with
  | .thrown => if duplicate p.formals then none else some .direct
  | .compare .. => some (if duplicate p.formals then .sloppy else .compare)

def Profile.eligible (strict : Bool) : Profile → Prop
  | .sloppy => strict = false
  | _ => True

theorem admitted {p : Program} {profile : Profile} {strict : Bool}
    (ok : p.profile = some profile) (legal : profile.eligible strict)
    (safe : (!(duplicate p.formals && p.directive)) = true)
    (s : (strict || p.directive) = true) : p.formals.Nodup := by
  apply Arguments.Selection.unique.mp
  cases dup : duplicate p.formals with
  | false => rfl
  | true =>
    rw [dup] at safe
    cases body : p.tail with
    | thrown => rw [Program.profile,body,dup] at ok;cases ok
    | compare =>
      rw [Program.profile,body,dup] at ok
      cases ok
      change strict = false at legal
      rw [legal] at s
      change p.directive = true at s
      rw [s] at safe
      cases safe
end JsProof.Test262.ArrayConcatItems
