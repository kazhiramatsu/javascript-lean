import Test262StringBoundGlobalNames
import Test262StringSplitTagged
import ObjectBoundProperties
import ObjectBoundForward

/-! A fresh extensible ordinary global with an inherited Object method.
Expose metadata on each target. bind itself is inherited from
Function.prototype. Split results point to the existing Array constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

inductive Method where
  | matching | split
  deriving Lean.ToExpr, DecidableEq

def base := StringPattern.initial.nodes.length
def objectCtor := base+1
def bindFn := base+2
def evalFn := base+3
def substringFn := base+4

def Method.name : Method → String
  | .matching => "match"
  | .split => "split"

def Method.target : Method → ObjectId
  | .matching => StringPattern.Method.matching.owner
  | .split => base

def Method.arity : Method → Nat
  | .matching => 1
  | .split => 2

def Method.label (m : Method) := BoundProperties.ascii m.name
def Method.node (m : Method) := proto functionPrototype
  [(Assign.lengthKey,BoundProperties.length m.arity),
   (key "name",BoundProperties.name m.label)]

def initial : World :=
  let h := StringPattern.initial
  let g := ((h.node globalId).getD {}).put (key "Object") (link objectCtor)
  let owner := ((h.node 13).getD {}).put (key "split") (link base)
  let functions := ((h.node functionPrototype).getD {}).put (key "bind") (link bindFn)
  let array := ((h.node 1).getD {}).put (key "constructor") (link RegExpOperand.arrayCtor)
  let t := (h.setNode globalId (g.put (key "eval") (link evalFn))).setNode 1 array
  let u := (t.setNode functionPrototype functions).setNode 13
    (owner.put (key "substring") (link substringFn))
  let v := u.setNode Method.matching.target Method.matching.node
  {v with nodes := v.nodes ++ [Method.split.node,
    proto functionPrototype [(key "prototype",.data (.object 0) false false false)],
    proto functionPrototype,proto functionPrototype,proto functionPrototype]}

def global := Objects.Value.object globalId
def objectText := Conversion.toStringKey
def standard := Objects.Value.object 3

def owners : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,
    ⟨objectCtor,key "prototype",.object 0⟩,⟨0,objectText,standard⟩]

def binding (id : String) (v : Objects.Value) : Lookup := ⟨globalId,key id,v⟩

theorem fresh :
    (∃ o, initial.node globalId = some o ∧ o.extensible = true ∧ o.own objectText = none) ∧
    Search initial globalId objectText 3 (some ⟨0,.data standard true false true⟩) ∧
    Search initial globalId Tagging.tagKey 3 none ∧ Resolved initial owners :=
  ⟨⟨_,rfl,rfl,rfl⟩,search_iff.mpr rfl,search_iff.mpr rfl,resolved rfl⟩

theorem receiver (strict : Bool) : (TopLevel.Goal.script strict).thisValue globalId = global := rfl

end JsProof.Test262.StringBoundGlobal
