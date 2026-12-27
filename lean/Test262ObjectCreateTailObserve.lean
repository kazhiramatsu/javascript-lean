import Test262ObjectCreateTailSyntax

/-!
For-in over an unmodified ordinary receiver with no enumerable ancestor
keys. Saving a key writes one actual array element and updates length.
Comparison uses postfix increment, a read of that position and the
short-circuited own-property expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectCreate (World State address evaluate assign hooks postInc record quietChain)

def nameOf : Key → Option Text
  | .string s => some s
  | .symbol _ => none

def names (o : Object) : List Text :=
  (o.ownKeys.filter (Creation.visible o)).filterMap nameOf

def projected (h : World) (array : ObjectId) : ObjectBox.World :=
  ⟨h.nodes,{locals := h.extra.locals,arrays := [array]}⟩

def buffer (h : World) (x : String) : Option ObjectId := do
  let i ← address h (.slot x)
  let a ← h.node i
  guard (decide (a.prototype = some ObjectBox.Brand.array.prototype))
  guard (Arrays.lengthOf a).isSome
  return i

def saved (h : World) (src : ObjectId) (buf : String) (name : Text) : Option World := do
  let arr ← buffer h buf
  guard (decide (src ≠ arr))
  let t ← ObjectBox.push (projected h arr) buf (.primitive (.text name))
  return ⟨t.nodes,h.extra⟩

def checked (h : World) (src : ObjectId) (buf index : String) (expected : Bool)
    (position : Nat) (name : Text) : Option World := do
  let arr ← buffer h buf
  guard (decide (src ≠ arr))
  let (old,next) ← postInc h.extra index
  guard (decide (old = num position))
  guard (position < Arrays.maxLength)
  let s : World := {h with extra := next}
  let (.normal item,t) ← Objects.get hooks.call s arr (Assign.indexKey position)
    (.object arr) s.nodes.length | none
  let obj ← t.node src
  let different := !ObjectBox.strict item (.primitive (.text name))
  let actual := different && (obj.own (.string name)).isSome
  guard (decide (actual = expected))
  return record t (.same (flag actual) (flag expected))

def iteration (h : World) (x : String) (src : ObjectId) (body : Loop) (i : Nat)
    (s : Text) : Option World := do
  let t ← assign h x (.primitive (.text s))
  let o ← t.node src
  guard (Creation.visible o (.string s))
  match body with
  | .save buf => saved t src buf s
  | .compare buf index expected => checked t src buf index expected i s

def walk (h : World) (x : String) (src : ObjectId) (body : Loop) (i : Nat) :
    List Text → Option World
  | [] => some h
  | s::ss => do
    let t ← iteration h x src body i s
    walk t x src body (i+1) ss

def acceptedSource (h : World) (src : ObjectId) (o : Object) : Loop → Bool
  | .save _ => decide (o.prototype = ObjectLineage.objectParent) &&
      decide (ObjectLineage.initial.nodes.length ≤ src)
  | .compare .. => h.extra.created.contains src && !(names o).isEmpty

def loop (h : World) (x src : String) (body : Loop) : Option World := do
  let i ← address h (.slot src)
  let o ← h.node i
  guard (acceptedSource h i o body)
  guard (quietChain h h.nodes.length o.prototype)
  guard (← Lineage.contains h i ObjectBox.Brand.ordinary.prototype)
  walk h x i body 0 (names o)

-- Only enumerable and configurable are supplied by the helper's caller.
-- The actual deletion takes effect and there is no restore option.
def verify (h : World) (obj : String) (field : Text) (e c : Bool) : Option World := do
  let i ← address h (.slot obj)
  guard (h.extra.created.contains i)
  let o ← h.node i
  let d ← o.own (.string field)
  guard (decide (d.enumerable = e))
  guard (quietChain h h.nodes.length o.prototype)
  guard (decide (ObjectCreate.watched o (.string field) o.ownKeys = e))
  guard (decide (d.configurable = c))
  let (.normal deleted,t) ← Test262.Properties.delete h i (.string field) | none
  guard (decide (deleted = c))
  let after ← t.node i
  guard (decide ((after.own (.string field)).isNone = c))
  return t
end JsProof.Test262.ObjectCreateTail
