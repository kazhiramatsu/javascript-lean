import Test262ArrayIntrinsicFallback

/-!
Only the brand of a Date is observable. Its time value is unrestricted.
A proxy takes its target's callability, not a copy of its DateValue.
The empty-argument IIFE may expose only its Arguments brand.
Prototype edits use the shared descriptor, Set and delete rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration

def Edit.command : Edit → ObjectTag.Command
  | .regexp s => .put (.prototype .regexp) (.literal (.primitive (.text s)))
  | .boxed s => .put (.prototype .number)
      (.build false .object (some (.literal (.primitive (.text s)))))
  | .json s => .install .json none (.data (.literal (.primitive (.text s))))
  | .eraseSet => .remove (.prototype .set)
  | .throwing => .install (.prototype .object) none (.getter .fail)

def Property.eval (h : World) : Property → Option (V × World)
  | .primitive d => some (.primitive d,h)
  | .symbol => ObjectTag.construct h false .symbol none
  | .fresh => some (allocate h ordinary)

def receiver (h : World) : Source → Option (V × World)
  | .literal p => do
    let (v,t) ← p.eval h
    return allocate t (ordinary.put joinKey (.fresh v))
  | .tagged s => some (allocate h (ordinary.put tagKey (.fresh (.primitive (.text s)))))
  | .empty => ObjectTag.evaluate h .blank
  | .arguments => ObjectTag.evaluate h .arguments
  | .json => ObjectTag.evaluate h .json
  | .managed => do
    guard (decide (ObjectTag.lookup h "revokeOnGet" = some (flag false) ∨
      ObjectTag.lookup h "revokeOnGet" = some (flag true)))
    ObjectTag.evaluate h (.slot "proxy")
  | .proxy true => ObjectTag.evaluate h (.proxy (.function .arrow))
  | .proxy false => do
    let (.object i,t) := ObjectTag.fresh h .date | none
    return ObjectTag.newProxy t i false none
  | .construct .date => some (ObjectTag.fresh h .date)
  | .construct n => ObjectTag.construct h true n none

def check : Expect → ObjectTag.Response → Bool
  | .same s,(.normal v,_) => decide (v = .primitive (.text s))
  | .same _,_ => false
  | .throws b,(r,h) => ObjectTag.matchesError b h r

inductive Matches : Expect → ObjectTag.Response → Prop where
  | same : Matches (.same s) (.normal (.primitive (.text s)),t)
  | throws : ObjectTag.Raised t test r → Matches (.throws test) (r,t)

theorem matches_result {e out} (ok : check e out = true) : Matches e out := by
  obtain ⟨r,t⟩ := out
  cases e with
  | throws => exact .throws (ObjectTag.matches_iff.mp ok)
  | same =>
    cases r with
    | normal v => cases of_decide_eq_true ok;exact .same
    | _ => cases ok

def invoke (h : World) (a : Source) (e : Expect) : Option World := do
  guard (resolve h)
  let (.object i,u) ← receiver h a | none
  let out ← fallback u i
  guard (check e out)
  guard (exact u i e)
  guard (decide (out.2.extra.invalid = false))
  return out.2

structure Invoked (h : World) (a : Source) (e : Expect) (t : World) : Prop where
  methodGet : Reads h arrayProto toStringKey (.object method)
  callGet : Reads h method (key "call") (.object callFn)
  absent : Reads h objectProto toStringKey .undef
  run : ∃ i u r, receiver h a = some (.object i,u) ∧ Dispatched u i (r,t) ∧
      Matches e (r,t) ∧ Exact u i e
  valid : t.extra.invalid = false

theorem invoked {h a e t} (ok : invoke h a e = some t) : Invoked h a e t := by
  obtain ⟨_,methodFound,ok⟩ := unpack ok
  obtain ⟨fn,fc,removed⟩ := resolved (guarded methodFound)
  obtain ⟨⟨v,u⟩,arg,ok⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨⟨r,_⟩,run,ok⟩ := unpack ok
    obtain ⟨_,expected,ok⟩ := unpack ok
    obtain ⟨_,reason,ok⟩ := unpack ok
    obtain ⟨_,valid,last⟩ := unpack ok
    cases last
    exact ⟨fn,fc,removed,⟨i,u,r,arg,dispatched run,matches_result (guarded expected),
      exact_reason (guarded reason)⟩,of_decide_eq_true (guarded valid)⟩
  | _ => cases ok

def step (h : World) : Command → Option World
  | .start => setup h
  | .arm => ObjectTag.write h "revokeOnGet" (flag true)
  | .edit e => ObjectTag.step h e.command
  | .invoke a e => invoke h a e

def Step (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .start => Setup h t
  | .arm => ObjectTag.write h "revokeOnGet" (flag true) = some t
  | .edit e => ObjectTag.Step h e.command t
  | .invoke a e => Invoked h a e t

theorem stepped {h c t} (ok : step h c = some t) : Step h c t := by
  cases c with
  | start => exact prepared ok
  | arm => exact ok
  | edit => exact ObjectTag.step_iff.mp ok
  | invoke => exact invoked ok
end JsProof.Test262.ArrayIntrinsic
