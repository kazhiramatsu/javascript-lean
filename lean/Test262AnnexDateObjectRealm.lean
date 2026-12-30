import Test262AnnexDateYearRead
import ObjectTag
import ObjectExoticPrimitive

/-! A fresh ordinary object, no [[DateValue]] or exotic conversion
hook, and the ordinary Object prototype in the same heap as Date. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.AnnexDateObject
open Objects Objects.Dates
open AnnexDate (table Ready)
open AnnexDateYear (W Operation perform Performed)
open GeneratorMeta (V key str num ascii)
open Objects.Assign (bind_some_iff)
open Conversion (valueOfKey toStringKey)
open AnnexDate (Entry prototype ordinary ordinary_call)

def objectPrototype : Object :=
  {properties := [(valueOfKey,.data (.object 46) true false true),
    (toStringKey,.data (.object 47) true false true)]}

def start : W :=
  let w := AnnexDate.initial ()
  let h := w.heap.setNode 7 objectPrototype
  let fn : Object := {prototype := some table.realm.functionProto}
  {w with heap := {h with nodes := h.nodes ++ [fn,fn]}}

def literal : Object := {prototype := some 7}
def argumentId := start.heap.nodes.length
def allocated : W := {start with heap := (start.heap.allocate literal).2}
def text := Tagging.ascii "[object Object]"
def object := Objects.Value.object argumentId
def hook := Symbols.Constant.toPrimitive.id

def unused : Calls Unit := fun _ _ _ h => (.typeError,h)
def tagging : Tagging.Operations Unit where
  realm := ⟨7,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k recv := Objects.get unused h i k recv 2

def conversions : Conversion.Operations Unit where
  get h i k := Objects.get unused h i k (.object i) 2
  callable _ v := decide (v = .object 46 ∨ v = .object 47)
  call h fn recv _ :=
    if fn = .object 46 then
      (Lineage.coerce tagging.realm h recv).map (Outcome.map Objects.Value.object)
    else if fn = .object 47 then Tagging.run tagging h recv else none

structure Converted : Prop where
  ready : Ready allocated
  fresh : start.heap.node argumentId = none
  inserted : start.heap.allocate literal = (argumentId,allocated.heap)
  node : allocated.heap.node argumentId = some literal
  absent : allocated.internal argumentId = none
  ordinary : Get unused allocated.heap argumentId (.symbol hook) object 2
    (.normal (.primitive .undef),allocated.heap)
  valueOf : Get unused allocated.heap argumentId valueOfKey object 2
    (.normal (.object 46),allocated.heap)
  same : Lineage.coerce tagging.realm allocated.heap object = some (.normal argumentId,allocated.heap)
  toString : Get unused allocated.heap argumentId toStringKey object 2
    (.normal (.object 47),allocated.heap)
  tag : Tagging.Describes tagging allocated.heap object
    (.normal (.primitive (.text text)),allocated.heap)
  primitive : Conversion.Exotic.FromObject conversions hook allocated.heap argumentId none
    (.normal (.primitive (.text text)),allocated.heap)

theorem ready : Ready allocated := by
  refine ⟨⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨prototype,rfl,ordinary .getTime rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,fun m h => ⟨prototype,rfl,ordinary m h⟩,ordinary_call⟩,?_,?_⟩
  · intro m; cases m <;> exact ⟨prototype,rfl,rfl⟩
  · intro m; cases m <;> rfl

theorem converted : Converted := by
  refine ⟨ready,rfl,rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,
    Tagging.sound rfl,?_⟩
  refine .fallback (method := .primitive .undef) (t:=allocated.heap) rfl rfl ?_
  refine .fallback (second := (.normal (some (.primitive (.text text))),allocated.heap))
    (.called (v:=.object 46) (out:=(.normal object,allocated.heap)) rfl rfl rfl) ?_
  exact .called (v:=.object 47) (out:=(.normal (.primitive (.text text)),allocated.heap))
    rfl rfl rfl

end JsProof.Test262.AnnexDateObject
