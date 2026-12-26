import Test262ArrayRead
import ObjectPrototypeWalk
import Test262PropertyHelper

/-! A closed realm for Array allocation, primitive wrappers, own and
inherited data reads. The slot table preserves new object identities.
Only the visible own properties and prototype links are materialized.
No mutation of intrinsic bindings or user code during coercion is allowed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

abbrev V := Objects.Value

def objectProto : ObjectId := 0
def functionProto : ObjectId := 1
def arrayProto : ObjectId := 2
def arrayCtor : ObjectId := 3
def objectString : ObjectId := 4
private def functionString : ObjectId := 5
private def arrayString : ObjectId := 6

def Builtin.id : Builtin → ObjectId
  | .array => arrayCtor
  | .arrayProto => ArrayScripts.arrayProto
  | .functionProto => ArrayScripts.functionProto
  | .objectString => ArrayScripts.objectString

structure State where
  names : List (String × V) := []
  arrays : List ObjectId := [arrayProto]
  wrappers : List (ObjectId × Datum) := []

abbrev Realm := Heap State

private def toStringKey : Key := .string (Assignments.ascii "toString")
private def routine (id : ObjectId) : Descriptor := .data (.object id) true false true
private def arity (n : Nat) : Descriptor := .data (.primitive (.number (.ofNat n))) false false true
private def function (n : Nat) : Object :=
  {prototype := some functionProto, properties := [(Assign.lengthKey,arity n)]}

def initial : Realm :=
  {extra := {}, nodes := [
    {properties := [(toStringKey,routine objectString)]},
    {prototype := some objectProto,
      properties := [(Assign.lengthKey,arity 0),(toStringKey,routine functionString)]},
    (Arrays.build (some objectProto) 0 []).put toStringKey (routine arrayString),
    function 1, function 0, function 0, function 0
  ]}

def lookup (h : Realm) (name : String) : Option V :=
  (h.extra.names.find? (fun pair => pair.1 == name)).map Prod.snd

def declare (h : Realm) (id : String) (value : V) : Realm :=
  {h with extra := {h.extra with names := (id,value) :: h.extra.names}}

def isArray (h : Realm) (id : ObjectId) : Bool := h.extra.arrays.contains id
def isFunction (i : ObjectId) : Bool :=
  [functionProto,arrayCtor,objectString,functionString,arrayString].contains i

def visible (h : Realm) (id : ObjectId) : Bool := isArray h id || isFunction id

def allocate (h : Realm) (o : Object) : V × Realm :=
  let (id,next) := h.allocate o
  (.object id,{next with extra := {h.extra with arrays := id :: h.extra.arrays}})

def box (h : Realm) (d : Datum) : V × Realm :=
  let (id,next) := h.allocate {}
  (.object id,{next with extra := {h.extra with wrappers := (id,d) :: h.extra.wrappers}})

def Atom.eval (h : Realm) : Atom → Option (V × Realm)
  | .literal p => some (.primitive p.value,h)
  | .box p => some (ArrayScripts.box h p.value)
  | .localRef name => (lookup h name).map (fun v => (v,h))

def arguments (h : Realm) : List Atom → Option (List V × Realm)
  | [] => some ([],h)
  | x :: rest => do
    let (v,next) ← x.eval h
    let (vs,final) ← arguments next rest
    return (v :: vs,final)

def elements (h : Realm) : List (Option Atom) → Option (Arrays.Slots × Realm)
  | [] => some ([],h)
  | none :: rest => do
    let (vs,final) ← elements h rest
    return (none :: vs,final)
  | some x :: rest => do
    let (v,next) ← x.eval h
    let (vs,final) ← elements next rest
    return (some v :: vs,final)

-- Both direct forms have the intrinsic Array as the effective newTarget.
def Base.eval (h : Realm) : Base → Option (V × Realm)
  | .atom a => a.eval h
  | .builtin b => some (.object b.id,h)
  | .literal items => do
    let (vs,next) ← elements h items
    let o ← Arrays.literal (some arrayProto) vs
    return allocate next o
  | .invoke _ args => do
    let (vs,next) ← arguments h args
    let o ← Arrays.construct (some arrayProto) vs
    return allocate next o

def noCalls : Calls State := fun _ _ _ h => (.typeError,h)

def read (h : Realm) (id : ObjectId) (k : Key) : Option (V × Realm) :=
  match Objects.get noCalls h id k (.object id) h.nodes.length with
  | some (.normal v,next) => some (v,next)
  | _ => none

def tagged (h : Realm) (id : ObjectId) : Option (V × Realm) :=
  if isArray h id then some (.primitive (.text (Assignments.ascii "[object Array]")),h)
  else if isFunction id then some (.primitive (.text (Assignments.ascii "[object Function]")),h)
  else none

def readBase (h : Realm) (b : Base) : Option (ObjectId × Realm) := do
  let (.object id,next) ← b.eval h | none
  guard (visible next id)
  return (id,next)

def inherited (h : Realm) (proto id : ObjectId) : Option Bool := do
  let o ← h.node id
  Prototypes.walk h proto o.prototype h.nodes.length

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .base b => b.eval h
  | .read b key => do
    let (id,next) ← readBase h b
    ArrayScripts.read next id (← key.key)
  | .owns b key => do
    let (id,next) ← readBase h b
    let o ← next.node id
    return (.primitive (.flag (o.own (← key.key)).isSome),next)
  | .tag b => do
    let (id,next) ← readBase h b
    tagged next id
  | .callTag b key => do
    let (id,next) ← readBase h b
    let (.object method,ready) ← ArrayScripts.read next id (← key.key) | none
    guard (method = objectString)
    tagged ready id
  | .typeof b => do
    let (.object id,next) ← b.eval h | none
    let tag := if isFunction id then "function" else "object"
    return (.primitive (.text (Assignments.ascii tag)),next)
  | .proto b => do
    let (id,next) ← readBase h b
    let o ← next.node id
    let value : V := match o.prototype with | none => .primitive .null | some p => .object p
    return (value,next)
  | .inherits p b => do
    let (id,next) ← readBase h b
    return (.primitive (.flag (← inherited next p.id id)),next)
  | .instance b => do
    let (id,next) ← readBase h b
    return (.primitive (.flag (← inherited next arrayProto id)),next)

end JsProof.Test262.ArrayScripts
