import ObjectRegExpGroupLookup
import Test262RegExpAlternative
import Test262RegExpIndexViewBase
import Test262RegExpCallbackBridge

/-! Keep the RegExp and Array prototype identities shared by the
ordinary property, replacement and custom exec paths. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpShadow
open Objects
open StringScripts (State World getter proto)
open RegExpIterator (functionPrototype globalId)
open RegExpSteps (ops)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIndexView (arrayName getProto)
open RegExpSource (objectCtor)
open PrimitiveHome (key)

def stringSite : StringMethodLoan.Site :=
  ⟨key "replace",RegExpIndexView.initial.nodes.length⟩

def initial : World :=
  let h := RegExpIndexView.initial
  let o := ((h.node 13).getD {}).put stringSite.key (BoxedBrand.link stringSite.id)
  let t := h.setNode 13 o
  let fn := proto functionPrototype
  let u := (t.setNode StringFlags.replace fn).setNode StringMatchIterator.builtinExec fn
  (u.allocate fn).2

def arrayPath : List Lookup :=
  [arrayName,⟨RegExpOperand.arrayCtor,key "prototype",.object ops.arrayPrototype⟩]

def objectPath : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,⟨objectCtor,key "getPrototypeOf",.object getProto⟩]

theorem links : Resolved initial arrayPath ∧ Resolved initial objectPath ∧
    RegExpTemplate.globalRef.Read initial ∧ RegExpTemplate.baseRef.Read initial ∧
    RegExpIndexView.absentName.Read initial ∧
    (Lookup.mk StringFlags.prototype StringFlags.replacementKey (.object StringFlags.replace)).Read
      initial := ⟨resolved rfl,resolved rfl,Lookup.read rfl,Lookup.read rfl,
        Lookup.read rfl,Lookup.read rfl⟩

def ref (i : ObjectId) (h : World) := do
  let (.object j,_) ← StringMutation.read h i RegExpUnit.groupsKey | none
  return j

def Group (i j : ObjectId) (h : World) :=
  Get getter h i RegExpUnit.groupsKey (.object i) 3 (.normal (.object j),h)

theorem reference (ok : ref i h = some j) : Group i j h := by
  obtain ⟨⟨v,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  have frame := RegExpExecReuse.preserved read
  subst t
  cases v with
  | primitive | symbol => cases rest
  | object => cases rest;exact StringMutation.read_iff.mp read

end JsProof.Test262.RegExpShadow
