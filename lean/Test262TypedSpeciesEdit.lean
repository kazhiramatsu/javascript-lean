import Test262TypedSpeciesRealm

/-!
Treat assignment as ordinary Set on a noncanonical property. Resolve
sample.constructor before reaching the symbol holder. Accessor definitions
use ValidateAndApplyPropertyDescriptor with the actual prior descriptor,
including the existing prototype property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)

inductive Edit where
  | write (site : Site) (value : V)
  | getter (site : Site) (abrupt : Bool)
  deriving Repr, Lean.ToExpr

def Edit.site : Edit → Site
  | .write base _ | .getter base _ => base

def fields (abrupt : Bool) : Objects.Properties.Fields :=
  {getter:=some (some (if abrupt then 5 else 4))}

def perform (h : Memory) (i : Nat) : Edit → Option Memory
  | .write site v => do
    let (.normal true,t) ← Objects.set call h i site.key v (.object i) 4 | none
    return t
  | .getter site abrupt => do
    let old ← h.node i
    let next ← Objects.Properties.define old site.key (fields abrupt)
    return h.setNode i next

def applyEdit (h : Memory) (x : Edit) := do
  let (i,t) ← locate h x.site
  perform t i x

inductive Applied (h : Memory) (i : Nat) : Edit → Memory → Prop where
  | write : Objects.Set call h i site.key v (.object i) 4 (.normal true,t) →
      Applied h i (.write site v) t
  | getter : h.node i = some old → Objects.Properties.Applied old site.key
      (fields abrupt) next → Applied h i (.getter site abrupt) (h.setNode i next)

structure Changed (h : Memory) (e : Edit) (t : Memory) : Prop where
  ordinary : TypedArrayIndex.Classified e.site.key .ordinary
  done : ∃ i u, Located h e.site i u ∧ Applied u i e t

theorem ordinary_key (s : Site) : TypedArrayIndex.Classified s.key .ordinary := by
  cases s
  · exact ordinary.1
  · exact ordinary.1
  · exact ordinary.2

theorem applied {h t : Memory} (ok : perform h i e = some t) : Applied h i e t := by
  cases e with
  | write site v =>
    obtain ⟨⟨answer,u⟩,wrote,tail⟩ := unpack ok
    cases answer with
    | normal flag =>
      cases flag with
      | false => cases tail
      | true => cases tail;exact .write (Objects.set_iff.mpr wrote)
    | _ => cases tail
  | getter site abrupt =>
    obtain ⟨old,hit,rest⟩ := unpack ok
    obtain ⟨next,defined,tail⟩ := unpack rest
    cases tail
    exact .getter hit (Objects.Properties.define_iff.mp defined)

theorem changed {h t : Memory} (ok : applyEdit h e = some t) : Changed h e t := by
  obtain ⟨⟨i,u⟩,found,ran⟩ := unpack ok
  exact ⟨ordinary_key _,i,u,located found,applied ran⟩

theorem inherited :
    Objects.Properties.Applied concrete ctorKey (fields false)
      {properties:=[(ctorKey,.accessor (some 4) none false true)]} :=
  Objects.Properties.define_iff.mp rfl
end JsProof.Test262.TypedSpecies
