import Test262TypedSpeciesDefaultCreate
import ObjectHasInstance

/-!
A repeated source may use the inherited constructor or hold an own
non-writable property. Even an override to the very same constructor is
an own property. Resolve the inherited species accessor on its receiver,
then check the instance against the prototype of that constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedSpecies (Memory resultId outputBuffer selection)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayFamily (Family)
open TypedArrays.Species (big)
open DataViews (Bytes zeros)
open TypedArrayResize (format)
open SpeciesConstructor (ctorKey Selected)

inductive Choice where
  | inherited | identical | distinct
  deriving Repr, Lean.ToExpr

def which (own : Bool) (e k : Element) :=
  if own then if k = e then Choice.identical else .distinct else .inherited

namespace Choice

def own : Choice → Bool
  | .inherited => false
  | _ => true

def ctor : Choice → ObjectId
  | .distinct => 6
  | _ => 2

def proto : Choice → ObjectId
  | .distinct => 16
  | _ => 1

def intrinsic (p : ObjectId) : Object :=
  {prototype:=some 14,properties:=[(key "prototype",.data (.object p) false false false)]}

def initial : Memory :=
  let h := (TypedSpecies.initial.setNode 2 (intrinsic 1)).setNode 6 (intrinsic 16)
  let t := h.setNode 16 {properties:=[(ctorKey,.data (.object 6) true false true)]}
  t.setNode resultId {}

def fields (c : Choice) : Properties.Fields := {value:=some (.object c.ctor)}

def receiver : Object := {prototype:=some 1}
def shadow (c : Choice) := receiver.put ctorKey (.data (.object c.ctor) false false false)

def home (c : Choice) := if c.own then initial.setNode 0 c.shadow else initial

def selected (c : Choice) := (TypedSpecies.call 15 (.object c.ctor) [] c.home).2
def allocate (c : Choice) (h : Memory) := h.setNode resultId {prototype:=some c.proto}
def after (c : Choice) := c.allocate c.selected

def instanceOps : HasInstance.Ops TypedSpecies.State where
  callable _ i := decide (i = 2 ∨ i = 6)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := get TypedSpecies.call h i (key "prototype") (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

structure Applied (c : Choice) : Prop where
  ordinary : TypedArrayIndex.Classified ctorKey .ordinary
  first : initial.node 0 = some receiver
  define : c.own = true → Properties.Applied receiver ctorKey c.fields c.shadow
  constructor : Get TypedSpecies.call c.home 0 ctorKey (.object 0) 4 (.normal (.object c.ctor),c.home)
  getter : Selected selection c.home 0 (.normal c.ctor,c.selected)
  calls : c.selected.extra.calls = [⟨15,.object c.ctor,[]⟩]
  proto : Get TypedSpecies.call c.selected c.ctor (key "prototype") (.object c.ctor) 2
    (.normal (.object c.proto),c.selected)
  confirms : HasInstance.ResultOf instanceOps c.after (.object c.ctor) (.object resultId)
    (.normal true,c.after)
  retained : c.after.node 0 = c.home.node 0

set_option maxHeartbeats 800000 in
theorem applied (c : Choice) : c.Applied := by
  cases c <;>
    exact ⟨TypedSpecies.ordinary.1,rfl,fun _ => Properties.define_iff.mp rfl,
      get_iff.mpr rfl,SpeciesConstructor.run_iff.mp rfl,rfl,get_iff.mpr rfl,
      HasInstance.run_iff.mp rfl,rfl⟩

end Choice
end JsProof.Test262.TypedRABZero
