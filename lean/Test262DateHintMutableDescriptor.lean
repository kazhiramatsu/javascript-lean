import Test262DateHintMutableEquality

/-! Observe the name and the symbol descriptor after all writes. The
descriptor is materialized as a distinct ordinary object before any
of the three Boolean fields is compared. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)
open IntrinsicOwn (Reads Fresh)

structure Surface where
  name : Text
  configurable : Bool
  enumerable : Bool
  writable : Bool
  deriving Lean.ToExpr

def inspect (s : State) (p : Surface) : Option Unit := do
  let .primitive x ← own s.heap 9 (key "name") | none
  guard (same x (.text p.name))
  guard (required s.heap 12 (key "getOwnPropertyDescriptor") (.object 20))
  guard (required s.heap 0 (key "prototype") (.object 1))
  guard (required s.heap 10 (key "toPrimitive") (.symbol symbol))
  let o ← s.heap.node 1
  guard (o.own (.symbol symbol) = some hook)
  guard (same (.flag true) (.flag p.configurable))
  guard (same (.flag false) (.flag p.enumerable))
  guard (same (.flag false) (.flag p.writable))

structure Observed (s : State) (p : Surface) : Prop where
  name : ∃ x, Reads s.heap 9 (key "name") (.primitive x) ∧
    Harness.Returns (some true) x (.text p.name)
  method : Reads s.heap 12 (key "getOwnPropertyDescriptor") (.object 20)
  prototype : Reads s.heap 0 (key "prototype") (.object 1)
  symbolRead : Reads s.heap 10 (key "toPrimitive") (.symbol symbol)
  descriptor : ∃ i t,
    IntrinsicOwn.getOwnDescriptor s.heap 1 7 (.symbol symbol) = some (.normal (.object i),t) ∧
    Fresh s.heap t 7 i hook ∧
    Reads t i (key "configurable") (flag true) ∧ Reads t i (key "enumerable") (flag false) ∧
    Reads t i (key "writable") (flag false)
  configurable : Harness.Returns (some true) (.flag true) (.flag p.configurable)
  enumerable : Harness.Returns (some true) (.flag false) (.flag p.enumerable)
  writable : Harness.Returns (some true) (.flag false) (.flag p.writable)

theorem observed {s p u} (ok : inspect s p = some u) : Observed s p := by
  obtain ⟨v,name,r⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive x =>
    obtain ⟨_,nameOK,h⟩ := Assign.bind_some_iff.mp r
    obtain ⟨_,method,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,prototype,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,sym,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨o,node,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,slot,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,cfg,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,enum,writable⟩ := Assign.bind_some_iff.mp h
    obtain ⟨i,t,got,fresh⟩ := IntrinsicOwn.returned node (guarded slot) 7
    exact ⟨⟨x,ownRead name,sameResult (guarded nameOK)⟩,requiredRead (guarded method),
      requiredRead (guarded prototype),requiredRead (guarded sym),
      ⟨i,t,got,fresh,fresh.read (f:=.configurable) rfl,fresh.read (f:=.enumerable) rfl,
        fresh.read (f:=.writable) rfl⟩,sameResult (guarded cfg),sameResult (guarded enum),
      sameResult (guarded writable)⟩
  | _ => cases r

end JsProof.Test262.DateHintMutable
