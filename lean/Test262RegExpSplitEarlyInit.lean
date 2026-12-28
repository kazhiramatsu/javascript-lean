import Test262RegExpSplitRealm
import Test262RegExpMatchErrorTerms

/-! Poisoned borrowed receivers. A getter on the holder is installed
through ordinary Object.defineProperty and ToPropertyDescriptor.
The wrapper object literal around a holder is evaluated later, after
the borrowed method and its call property have been resolved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitEarly
open Objects
open StringScripts (World proto)
open StringFlags (Realm)
open RegExpMatch (Resolved resolved resolve raising)
open RegExpSplitRealm (holder plain realm definers)
open RegExpMatchReject (speciesKey)
open StringMatchIterator (species)
open Strings.Protocol (flags)
open SpeciesConstructor (ctorKey)

inductive Source where
  | constructorGetter
  | flagsGetter
  | conversion
  | symbol (kind : RegExpProtocol.Kind)
  | speciesGetter
  deriving Lean.ToExpr

structure Context where
  realm : Realm
  id : ObjectId
  wrapper : Bool := false

def pause (p : ObjectId × Realm) : Context := ⟨p.2,p.1,false⟩

def poisoned : RegExpMatch.Fields :=
  [(Conversion.toStringKey,RegExpMatchError.raise)]

def setup (h : World) : Source → Option Context
  | .constructorGetter => some (pause (raising (realm h) ctorKey))
  | .flagsGetter => some (pause (raising (realm h) flags))
  | .conversion => do
    let (i,t) := h.allocate (proto 0)
    let (j,u) ← RegExpMatch.fields t poisoned
    return ⟨realm (u.setNode i (proto 0 [(flags,.fresh (.object j))])),i,false⟩
  | .symbol k =>
    let (i,t) := h.allocate (proto 0)
    if resolve t k.name then
      some ⟨realm (t.setNode i (proto 0 [(flags,.fresh (.symbol k.symbol.id))])),i,false⟩
    else none
  | .speciesGetter => do
    let (fn,t) := holder h
    if resolve t definers && resolve t speciesKey then
      let r ← StringFlags.define (realm t) fn species (.getter .error)
      return ⟨r,fn,true⟩
    else none

inductive Ready (h : World) : Source → Context → Prop where
  | constructorGetter : Ready h .constructorGetter (pause (raising (realm h) ctorKey))
  | flagsGetter : Ready h .flagsGetter (pause (raising (realm h) flags))
  | conversion : h.allocate (proto 0) = (i,t) → RegExpMatch.fields t poisoned = some (j,u) →
      Ready h .conversion ⟨realm (u.setNode i (proto 0 [(flags,.fresh (.object j))])),i,false⟩
  | symbol (k : RegExpProtocol.Kind) : h.allocate (proto 0) = (i,t) → Resolved t k.name →
      Ready h (.symbol k) ⟨realm (t.setNode i (proto 0 [(flags,.fresh (.symbol k.symbol.id))])),i,false⟩
  | speciesGetter : holder h = (fn,t) → Resolved t definers → Resolved t speciesKey →
      StringFlags.Defined (realm t) fn species (.getter .error) r →
      Ready h .speciesGetter ⟨r,fn,true⟩

theorem ready (ok : setup h src = some c) : Ready h src c := by
  cases src with
  | constructorGetter => cases ok;exact .constructorGetter
  | flagsGetter => cases ok;exact .flagsGetter
  | conversion =>
    rw [setup] at ok
    dsimp only at ok
    obtain ⟨⟨j,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .conversion rfl made
  | symbol k =>
    rw [setup] at ok
    dsimp only at ok
    split at ok
    next yes => cases ok;exact .symbol k rfl (resolved yes)
    next => cases ok
  | speciesGetter =>
    rw [setup] at ok
    dsimp only at ok
    split at ok
    next hit =>
      obtain ⟨r,made,done⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨first,next⟩ := Bool.and_eq_true_iff.mp hit
      cases done
      exact .speciesGetter rfl (resolved first) (resolved next) (StringFlags.defined made)
    next => cases ok

def Context.receiver (c : Context) :=
  if c.wrapper then plain c.realm.heap c.id else (c.id,c.realm.heap)

end JsProof.Test262.RegExpSplitEarly
