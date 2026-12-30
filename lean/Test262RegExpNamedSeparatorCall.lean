import Test262RegExpNamedSeparatorEntry

/-! Dispatch the recovered RegExp.prototype[@@split] through the
String protocol. Both the symbolic lookup and the native split are
retained in the postcondition for structural comparison of results. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpNamedSeparator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open StringFlags (Realm create)
open RegExpTextSeparator (Source)
open Strings.Protocol (Input getV Executed)
open RegExpTextSeparator (request splitId)
open RegExpTemplate (text)

def library (scope : StringFlags.Scope) (x : Source) (p : Literal) :
    Strings.Protocol.Ops State :=
  let lib := StringFlags.ops scope
  {lib with strings.conversion := {lib.strings.conversion with
    callable := fun _ f => decide (f = .object splitId)
    call := fun h f self args => do
      guard (decide (f = .object splitId))
      let [v,lim] := args | none
      RegExpSplit.run (ops scope x p) h self v lim}}

def split (r : Realm) (x : Source) (p : Literal) (i : ObjectId) (s : Text) :
    Option (ObjectId × World) := do
  let (.normal method,t) ← getV (library r.scope x p) r.heap (request (text s) i .undef)
    | none
  guard (decide (method = .object splitId))
  let (.normal (.object a),u) ← RegExpSplit.run (ops r.scope x p) t (.object i) (text s) .undef
    | none
  return (a,u)

structure Applied (r : Realm) (x : Source) (p : Literal) (i : ObjectId) (s : Text)
    (a : ObjectId) (u : World) : Prop where
  semantics : Executed .es2025 (library r.scope x p) (request (text s) i .undef) r.heap
    (.normal (some (.object a)),u)
  delegated : ∃ t, getV (library r.scope x p) r.heap (request (text s) i .undef) =
    some (.normal (.object splitId),t) ∧
    RegExpSplit.Applied (ops r.scope x p) t (.object i) (text s) .undef (.normal (.object a),u)

theorem applied (ok : split r x p i s = some (a,u)) : Applied r x p i s a u := by
  obtain ⟨_,found,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next fn t =>
    obtain ⟨_,yes,tail⟩ := Assign.bind_some_iff.mp more
    have linked : fn = .object splitId := of_decide_eq_true (GeneratorMeta.guarded yes)
    subst fn
    obtain ⟨_,ran,last⟩ := Assign.bind_some_iff.mp tail
    split at last
    next =>
      cases last
      refine ⟨?_,t,found,RegExpSplit.run_iff.mp ran⟩
      exact Strings.Protocol.Then.normal found
        (.called (out := (.normal (.object a),u)) rfl (decide_eq_true rfl) ran)
    next => cases last
  next => cases more

end JsProof.Test262.RegExpNamedSeparator
