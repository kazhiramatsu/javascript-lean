import ObjectDateHint
import ObjectDateCallNow
import Test262DateJSONRealm

/-! A fresh function value is allocated for each assignment before
the writable data property is set. Ordinary Set succeeds in either
Script mode. The Date conversion hook remains the native function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateBoolean
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateHintRealm (fn symbol)
open Conversion (toStringKey valueOfKey)
open IntrinsicOwn (HasSlot)

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || i == 20 || i == 21}
def base := DateJSONRealm.world () []
def prototypeString := DateJSONRealm.put DateJSONRealm.proto "toString" 20
def prototype := DateJSONRealm.put prototypeString "valueOf" 21
def one := base.push fn none
def first := {one with heap:=one.heap.setNode 1 prototypeString}
def two := first.push fn none
def initial := {two with heap:=two.heap.setNode 1 prototype}

structure Installed : Prop where
  constructor : IntrinsicOwn.Reads base.heap 0 (key "prototype") (.object 1)
  textFresh : base.heap.node 20 = none ∧ one.heap.node 20 = some fn
  textWrite : ∀ call, Set call one.heap 1 toStringKey (.object 20) (.object 1) 1
    (.normal true,first.heap)
  constructorAgain : IntrinsicOwn.Reads first.heap 0 (key "prototype") (.object 1)
  valueFresh : first.heap.node 21 = none ∧ two.heap.node 21 = some fn
  valueWrite : ∀ call, Set call two.heap 1 valueOfKey (.object 21) (.object 1) 1
    (.normal true,initial.heap)

theorem installed : Installed :=
  ⟨IntrinsicOwn.HasSlot.read (DateJSONRealm.ready () []).base.ctor,⟨rfl,rfl⟩,
    fun _ => set_iff.mpr rfl,fun _ => get_iff.mpr rfl,⟨rfl,rfl⟩,fun _ => set_iff.mpr rfl⟩

structure Ready (w : World Unit) : Prop where
  base : DateRealm.Live realm .getTime w
  hook : HasSlot w.heap 1 (.symbol symbol) (.data (.object 9) false false true)
  text : HasSlot w.heap 1 toStringKey (.data (.object 20) true false true)
  value : HasSlot w.heap 1 valueOfKey (.data (.object 21) true false true)
  textFn : w.heap.node 20 = some fn
  valueFn : w.heap.node 21 = some fn

theorem ready : Ready initial :=
  ⟨⟨⟨DateHintRealm.owner,rfl,rfl⟩,⟨prototype,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨prototype,rfl,rfl⟩,⟨prototype,rfl,rfl⟩,⟨prototype,rfl,rfl⟩,rfl,rfl⟩

theorem Ready.keep {w t} (h : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨h.base.preserved ext,DateRealm.keeps ext h.hook,DateRealm.keeps ext h.text,
    DateRealm.keeps ext h.value,(ext.2 _ _ h.textFn).1,(ext.2 _ _ h.valueFn).1⟩

end JsProof.Test262.DateBoolean
