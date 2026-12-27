import ObjectArrayEdit
import Test262Callback
import Test262ConstructorCalls

/-! Source-level operations for six array methods. The ordinary receiver
model supports inherited data, getters on reads, strict data writes,
deletion and the existing ArraySetLength operation. An unsupported setter
does not count as a JavaScript exception. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Test262.EditScripts
open Objects ArrayUpdate
open ArrayEdit (Ops)

abbrev V := Objects.Value
abbrev Realm := SearchEffects.Realm
abbrev State := SearchEffects.State

def name : Method → String
  | .cut .slice => "slice"
  | .cut .splice => "splice"
  | .ends .pop => "pop"
  | .ends .push => "push"
  | .ends .shift => "shift"
  | .ends .unshift => "unshift"

def arity : Method → Nat
  | .cut _ => 2
  | .ends .pop | .ends .shift => 0
  | .ends .push | .ends .unshift => 1

def key (m : Method) := Key.string (Assignments.ascii (name m))

def offset : Method → Nat
  | .cut .slice => 0
  | .cut .splice => 1
  | .ends .pop => 2
  | .ends .push => 3
  | .ends .shift => 4
  | .ends .unshift => 5

def slot (m : Method) : ObjectId := SearchEffects.initial.nodes.length + offset m

def addMethod (h : Realm) (m : Method) : Realm :=
  let (i,t) := h.allocate (CallbackScripts.routine (arity m))
  let a := (t.node ArrayScripts.arrayProto).getD {}
  t.setNode ArrayScripts.arrayProto (a.put (key m) (.data (.object i) true false true))

def initial : Realm :=
  [.cut .slice,.cut .splice,.ends .pop,.ends .push,.ends .shift,.ends .unshift].foldl
    addMethod SearchEffects.initial

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",name m] ⟨["Array","prototype"],name m,name m,arity m⟩ := by
  cases m with
  | cut k => cases k <;> rfl
  | ends k => cases k <;> rfl

set_option maxHeartbeats 1200000 in
theorem installed (m : Method) :
    search initial ArrayScripts.arrayProto (key m) 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object (slot m)) true false true⟩) ∧
    initial.node (slot m) = some (CallbackScripts.routine (arity m)) := by
  cases m with
  | cut k => cases k <;> exact ⟨rfl,rfl⟩
  | ends k => cases k <;> exact ⟨rfl,rfl⟩

def update (h : Realm) (i : ObjectId) (result : Bool × Object) : Outcome State Unit :=
  (if result.1 then .normal () else .typeError,h.setNode i result.2)

def arrayPut (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  let o ← h.node i
  let (old,writable) ← Arrays.lengthOf o
  if k = Assign.lengthKey then
    if !writable then return (.typeError,h)
    let n ← ArrayScripts.toNumber (SearchEffects.project h) v
    match Arrays.asLength n with
    | none => return SearchEffects.raised h .rangeError
    | some size => return update h i (Arrays.resize o old size)
  return update h i (Arrays.writeElement o old writable k v)

def ordinaryPut (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  let (.normal success,t) ← Objects.set SearchEffects.total h i k v (.object i) h.nodes.length | none
  return (if success then .normal () else .typeError,t)

def put (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  let found ← search h i k h.nodes.length
  match found with
  | some ⟨_,.accessor _ (some _) ..⟩ => none
  | some ⟨_,.accessor _ none ..⟩ | some ⟨_,.data _ false ..⟩ => return (.typeError,h)
  | _ =>
    if ArrayScripts.isArray (SearchEffects.project h) i then arrayPut h i k v
    else ordinaryPut h i k v

def deleteFrom (h : Realm) (i : ObjectId) (k : Key) (o : Object) : Outcome State Unit :=
  match o.own k with
  | none => (.normal (),h)
  | some d =>
    if d.configurable then (.normal (),h.setNode i (o.erase k))
    else (.typeError,h)

def erase (h : Realm) (i : ObjectId) (k : Key) : Option (Outcome State Unit) :=
  (h.node i).map (deleteFrom h i k)

def ops : Ops State :=
  {base := {SearchEffects.ops with convert := CallbackScripts.offset}
   allocate := CallbackScripts.allocate
   create := CallbackScripts.create
   put := put
   erase := erase}

def lockLength (h : Realm) (i : ObjectId) : Option Realm := do
  guard (ArrayScripts.isArray (SearchEffects.project h) i)
  let o ← h.node i
  let (n,_) ← Arrays.lengthOf o
  return h.setNode i (Arrays.withLength o n false)

def frozen : Descriptor → Descriptor
  | .data value _ en _ => .data value false en false
  | .accessor getter setter en _ => .accessor getter setter en false

def freeze (o : Object) : Object :=
  {o with extensible := false, properties := o.properties.map (fun (k,d) => (k,frozen d))}

theorem frozen_preserves (o : Object) : (freeze o).prototype = o.prototype ∧
    (freeze o).extensible = false ∧ (freeze o).creationOrder = o.creationOrder := by
  refine ⟨rfl,rfl,?_⟩
  unfold Object.creationOrder freeze
  dsimp only
  rw [List.map_map]
  rfl

theorem frozen_own (o : Object) (k : Key) :
    (freeze o).own k = (o.own k).map frozen := by
  obtain ⟨proto,ext,props⟩ := o
  induction props with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨key,d⟩ := p
    let tail : Object := ⟨proto,ext,ps⟩
    change (if k = key then some (frozen d) else (freeze tail).own k) =
      (if k = key then some d else tail.own k).map frozen
    split
    · rfl
    · exact ih

def restrictObject (h : Realm) (i : ObjectId) (makeFrozen : Bool) : Option Realm := do
  guard (ArrayScripts.isArray (SearchEffects.project h) i || SearchEffects.ordinary h i)
  let o ← h.node i
  return h.setNode i (if makeFrozen then freeze o else {o with extensible := false})

end JsProof.Test262.EditScripts
