import ObjectRegExpGroupIndices
import Test262RegExpShadowRealm
import Test262RegExpTrack

/-! Give Object.keys its own method identity. The RegExp constructor,
its prototype, the Array prototype and the undefined global come from
the same projected realm as the ordinary named-group scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpGroupView
open Objects
open StringScripts (State World getter)
open RegExpMatch (Lookup Resolved resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSource (objectCtor)
open PrimitiveHome (key)
open RegExpSteps (ops)
open Values (Text)

def keysId := RegExpShadow.initial.nodes.length

def initial : World :=
  let base := RegExpShadow.initial
  let obj := ((base.node objectCtor).getD {}).put (key "keys") (BoxedBrand.link keysId)
  (base.setNode objectCtor obj).allocate (StringScripts.proto functionPrototype) |>.2

def keysPath : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,⟨objectCtor,key "keys",.object keysId⟩]

theorem links : Resolved initial keysPath ∧ RegExpIndexView.absentName.Read initial ∧
    RegExpTemplate.baseRef.Read initial ∧ Resolved initial RegExpShadow.arrayPath ∧
    initial.node keysId = some (StringScripts.proto functionPrototype) :=
  ⟨resolved rfl,Lookup.read rfl,Lookup.read rfl,resolved rfl,rfl⟩

def extra (d : Bool) : RegExpTracks.Extend State :=
  if d then RegExpGroupPositions.attach else RegExpTracks.plain

theorem extra_iff :
    extra d proto s ns a i h = some t ↔
      if d then RegExpGroupPositions.Attached proto s ns a i h t else h = t := by
  cases d with
  | false => exact ⟨Option.some.inj,fun eq => congrArg some eq⟩
  | true => exact RegExpGroupPositions.attached_iff

def child (h : World) (i : ObjectId) (k : Key) : Option ObjectId := do
  let (.object j,_) ← StringMutation.read h i k | none
  return j

def Child (h : World) (i : ObjectId) (k : Key) (j : ObjectId) :=
  Get getter h i k (.object i) 3 (.normal (.object j),h)

theorem accessed (ok : child h i k = some j) : Child h i k j := by
  unfold child at ok
  obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  have frame := RegExpExecReuse.preserved hit
  subst u
  cases v <;> cases done
  exact StringMutation.read_iff.mp hit

def ref (h : World) (i : ObjectId) (d : Bool) := do
  let j ← if d then child h i RegExpIndices.key else some i
  RegExpShadow.ref j h

inductive Reference (h : World) (i : ObjectId) : Bool → ObjectId → Prop where
  | groups : RegExpShadow.Group i g h → Reference h i false g
  | positions : Child h i RegExpIndices.key j → RegExpShadow.Group j g h → Reference h i true g

theorem reference (ok : ref h i d = some g) : Reference h i d g := by
  cases d with
  | false => exact .groups (RegExpShadow.reference ok)
  | true =>
    obtain ⟨j,indices,groups⟩ := Assign.bind_some_iff.mp ok
    exact .positions (accessed indices) (RegExpShadow.reference groups)

end JsProof.Test262.RegExpGroupView
