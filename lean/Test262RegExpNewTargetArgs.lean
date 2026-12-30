import Test262RegExpNewTargetAccessor

/-! Resolve the callee, then the RegExp argument. The second
argument is a dense array of the previously saved references. The
third is the result of defining the prototype on a bound function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)

def references (p : Program) (o : Origin) :=
  [binding p.original (.object o.old),binding p.optionName (.object o.flags)]

def arguments (o : Origin) :=
  Arrays.literal (some 1) [some (.object o.old),some (.object o.flags)]

def setup (p : Program) : Option (Site × World) := do
  let (o,h) ← prepare p
  guard (resolve h (reflectPath ++ references p o))
  let array ← arguments o
  let (j,t) := h.allocate array
  let (fn,k,u) ← bind t
  let (g,w) ← define u k
  return (⟨o,j,fn,k,g⟩,w)

def Ready (p : Program) (x : Site) (w : World) :=
  ∃ h array t u, Prepared p x.toOrigin h ∧
    Resolved h (reflectPath ++ references p x.toOrigin) ∧ arguments x.toOrigin = some array ∧
    h.allocate array = (x.args,t) ∧ Bound t x.target x.bound u ∧ Defined u x.bound x.hook w

theorem ready (ok : setup p = some (x,w)) : Ready p x w := by
  obtain ⟨⟨o,h⟩,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨array,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨⟨fn,k,u⟩,l,m⟩ := Assign.bind_some_iff.mp f
  obtain ⟨⟨g,t⟩,r,last⟩ := Assign.bind_some_iff.mp m
  cases last
  exact ⟨h,array,_,u,prepared a,resolved (GeneratorMeta.guarded c),e,rfl,bound l,defined r⟩

end JsProof.Test262.RegExpNewTarget
