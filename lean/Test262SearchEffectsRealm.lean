import Test262SearchEffectsRead

/-! The data projection is shared with SearchScripts. Closures, the empty
constructor's prototype and error identities live in private state. User
calls are recorded in reverse order for an inexpensive observable trace. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values

abbrev V := Objects.Value

structure State where
  base : SearchScripts.State
  functions : List (ObjectId × Body) := []
  constructorProto : Option ObjectId := none
  children : List ObjectId := []
  errors : List (ObjectId × Fault) := []
  calls : List (ObjectId × V) := []

abbrev Realm := Heap State

def project (h : Realm) : SearchScripts.Realm := ⟨h.nodes,h.extra.base⟩
def merge (h : Realm) (next : SearchScripts.Realm) : Realm :=
  ⟨next.nodes,{h.extra with base := next.extra}⟩

def lifted {α : Type} (h : Realm) (ev : Option (α × SearchScripts.Realm)) : Option (α × Realm) :=
  ev.map fun (value,t) => (value,merge h t)

def lookup (h : Realm) (id : String) : Option V := ArrayScripts.lookup (project h) id
def bindName (h : Realm) (id : String) (v : V) : Realm :=
  merge h (ArrayScripts.declare (project h) id v)
def evalTerm (h : Realm) (v : Term) := lifted h (v.eval (project h))

def valueOfId : ObjectId := 12

def routine : Object :=
  {prototype := some ArrayScripts.functionProto,
   properties := [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true)]}

def initial : Realm :=
  let base := SearchScripts.initial
  let objectProto := ((base.node 0).getD {}).put Conversion.valueOfKey
    (.data (.object valueOfId) true false true)
  ⟨(base.setNode 0 objectProto).nodes ++ [routine],{base := base.extra}⟩

theorem initial_hooks :
    initial.node valueOfId = some routine ∧
    (initial.node 0).bind (fun o => o.own Conversion.valueOfKey) =
      some (.data (.object valueOfId) true false true) ∧
    (initial.node 0).bind (fun o => o.own Conversion.toStringKey) =
      some (.data (.object ArrayScripts.objectString) true false true) := ⟨rfl,rfl,rfl⟩

def register (h : Realm) (body : Body) : ObjectId × Realm :=
  let (id,t) := h.allocate routine
  (id,{t with extra := {t.extra with functions := (id,body) :: t.extra.functions}})

def findBody (h : Realm) (id : ObjectId) : Option Body :=
  (h.extra.functions.find? (fun p => p.1 == id)).map Prod.snd

def hookObject (h : Realm) (o : Object) : Methods → V × Realm
  | [] =>
    let (i,t) := h.allocate o
    (.object i,t)
  | (kind,program) :: rest =>
    let (id,t) := register h (.simple program)
    hookObject t (o.put kind.key (.fresh (.object id))) rest

def ordinary (h : Realm) (id : ObjectId) : Bool :=
  h.extra.children.contains id ||
    (decide (valueOfId < id) &&
     !ArrayScripts.isArray (project h) id &&
     !(h.extra.base.wrappers.any fun p => p.1 == id) &&
     (h.node id).any (fun o => o.prototype == some ArrayScripts.objectProto))

def setPrototype (h : Realm) (id : String) : Option Realm := do
  let .object proto ← lookup h id | none
  guard (ordinary h proto)
  return {h with extra := {h.extra with constructorProto := some proto}}

def child (h : Realm) : Option (V × Realm) := do
  let proto ← h.extra.constructorProto
  let (i,t) := h.allocate {prototype := some proto}
  return (.object i,{t with extra := {t.extra with children := i :: t.extra.children}})

def Item.eval (h : Realm) : Item → Option (V × Realm)
  | .term a => evalTerm h a
  | .methods hooks => some (hookObject h SearchScripts.plain hooks)
  | .function =>
    let (i,t) := register h (.simple ⟨[],.normal (.scalar (.constant .undef))⟩)
    some (.object i,t)
  | .child => SearchEffects.child h

def evalList {α : Type} (ev : Realm → α → Option (V × Realm)) (h : Realm) :
    List α → Option (List V × Realm)
  | [] => some ([],h)
  | x :: rest => do
    let (v,next) ← ev h x
    let (vs,final) ← evalList ev next rest
    return (v :: vs,final)

def fields (h : Realm) (o : Object) : List (Key × Item) → Option (V × Realm)
  | [] =>
    let (i,t) := h.allocate o
    some (.object i,t)
  | (k,item) :: rest => do
    let (v,t) ← item.eval h
    fields t (o.put k (.fresh v)) rest

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .basic b => lifted h (b.eval (project h))
  | .item a => a.eval h
  | .record fields => SearchEffects.fields h SearchScripts.plain fields
  | .construct items => do
    let (vs,t) ← evalList Item.eval h items
    let o ← Arrays.construct (some ArrayScripts.arrayProto) vs
    lifted t (some (ArrayScripts.allocate (project t) o))

end JsProof.Test262.SearchEffects
