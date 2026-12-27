import ObjectArraySpeciesTrace
import Test262AccessorEffects

/-! A fresh Script heap for array allocation. It carries distinct
objects for all modeled intrinsics and user functions. Foreign intrinsics
are allocated once on an explicit call to the test harness host hook.
The realm abstraction only exposes Array, Object and their prototypes. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesScripts
open Objects ArraySpecies

abbrev V := Objects.Value
def index := ArrayCallback.indexValue
def prototypeKey : Key := .string (Assignments.ascii "prototype")
def proxyKey : Key := .string (Assignments.ascii "proxy")
def plainObject : Object := {prototype := some ArrayScripts.objectProto}

inductive Layout where
  | setter
  | writable
  | closed
  deriving Lean.ToExpr, Repr

inductive Body where
  | empty
  | identity
  | pass
  | signal
  | add (name : String) (amount : Nat)
  | block (kind : Layout)
  | species
  deriving Lean.ToExpr, Repr

inductive Fault where
  | typeError
  | range
  | harness
  deriving Lean.ToExpr, Repr, DecidableEq

/-- [[Call]] and [[Construct]] are fixed at creation, independently of
the revocable reference to the proxy target. -/
structure Methods where
  call : Bool
  construct : Bool

structure State where
  names : List (String × V) := []
  arrays : List ObjectId := [ArrayScripts.arrayProto]
  functions : List (ObjectId × Body) := []
  errors : List (ObjectId × Fault) := []
  methods : List (ObjectId × Methods) := []
  proxies : List (ObjectId × Option ObjectId) := []
  records : List (ObjectId × ObjectId) := []
  calls : List (ObjectId × V × List V) := []
  foreign : Option (ObjectId × ObjectId) := none

abbrev Realm := Heap State

def entry {A : Type} (i : ObjectId) : List (ObjectId × A) → Option A
  | [] => none
  | (j,a) :: rest => if i = j then some a else entry i rest

theorem entry_hit {A : Type} (i : ObjectId) (a : A) (rest : List (ObjectId × A)) :
    entry i ((i,a) :: rest) = some a := by rw [entry,ite_eq_left rfl]

def lookup (h : Realm) (name : String) : Option V :=
  (h.extra.names.find? (fun item => item.1 == name)).map Prod.snd

def put (h : Realm) (name : String) (v : V) : Realm :=
  {h with extra := {h.extra with names := (name,v) :: h.extra.names}}

theorem reads_put (h : Realm) (name : String) (v : V) : lookup (put h name v) name = some v := by
  rw [lookup,put,List.find?_cons]
  dsimp only
  rw [show (name == name) = true from decide_eq_true rfl]
  rfl

def register (h : Realm) (id : ObjectId) (body : Body) : Realm :=
  {h with extra := {h.extra with functions := (id,body) :: h.extra.functions}}

def mark (h : Realm) (id : ObjectId) : Realm :=
  {h with extra := {h.extra with arrays := id :: h.extra.arrays}}

def note (h : Realm) (id : ObjectId) (receiver : V) (args : List V) : Realm :=
  {h with extra := {h.extra with calls := (id,receiver,args) :: h.extra.calls}}

def raises {A : Type} (h : Realm) (fault : Fault) : Outcome State A :=
  let (i,t) := h.allocate plainObject
  (.throwValue (.object i),{t with extra := {t.extra with errors := (i,fault) :: t.extra.errors}})

def matchesError (h : Realm) (fault : Fault) : Objects.Completion V → Bool
  | .typeError => decide (fault = .typeError)
  | .throwValue (.object i) => decide (entry i h.extra.errors = some fault)
  | _ => false

def routine (proto len : Nat) : Object :=
  {prototype := some proto,properties := [(Assign.lengthKey,.data (index len) false false true)]}

def speciesDescriptor (id : ObjectId) := Descriptor.accessor (some id) none false true
def ctorDescriptor (id : ObjectId) := Descriptor.data (.object id) true false true

def initial : Realm :=
  let h : Realm := {nodes := ArrayScripts.initial.nodes,extra := {}}
  let (getId,t) := h.allocate (routine ArrayScripts.functionProto 0)
  let a := (t.node ArrayScripts.arrayProto).getD {}
  let c := (t.node ArrayScripts.arrayCtor).getD {}
  let u := t.setNode ArrayScripts.arrayProto (a.put ctorKey (ctorDescriptor ArrayScripts.arrayCtor))
  let fn := c.put prototypeKey (.data (.object ArrayScripts.arrayProto) false false false)
  let r := u.setNode ArrayScripts.arrayCtor (fn.put speciesKey (speciesDescriptor getId))
  register r getId .species

theorem intrinsic_prototype :
    ∃ o, initial.node ArrayScripts.arrayCtor = some o ∧
      o.own prototypeKey = some (.data (.object ArrayScripts.arrayProto) false false false) := ⟨_,rfl,rfl⟩

def directKind (h : Realm) (id : ObjectId) : ArraySpecies.Kind :=
  if id = ArrayScripts.arrayCtor then .array 0
  else if h.extra.foreign.any (fun x => x.1 == id) then .array 1
  else if h.extra.foreign.any (fun x => x.2 == id) then .constructor
  else match entry id h.extra.functions with
    | some .species | none => .other
    | some _ => .constructor

/-- A proxy is never the intrinsic Array constructor of another realm. -/
def kind (h : Realm) (id : ObjectId) : ArraySpecies.Kind :=
  match entry id h.extra.methods with
  | some m => if m.construct then .constructor else .other
  | none => directKind h id

def foreignHeap (h : Realm) : Realm :=
  let base := h.nodes.length
  let (obj,t) := h.allocate ({properties := [(ctorKey,ctorDescriptor (base+4))]} : Object)
  let (fn,u) := t.allocate (routine obj 0)
  let array := (Arrays.build (some obj) 0 []).put ctorKey (ctorDescriptor (base+3))
  let (proto,v) := u.allocate array
  let arrayFn := (routine fn 1).put prototypeKey (.data (.object proto) false false false)
  let (arrayCtor,w) := v.allocate (arrayFn.put speciesKey (speciesDescriptor (base+5)))
  let (objectCtor,x) := w.allocate ((routine fn 1).put prototypeKey (.data (.object obj) false false false))
  let (getter,y) := x.allocate (routine fn 0)
  let z := register (mark y proto) getter .species
  {z with extra := {z.extra with foreign := some (arrayCtor,objectCtor)}}

theorem separate_realms :
    kind (foreignHeap initial) ArrayScripts.arrayCtor = .array 0 ∧
    ∃ a o, (foreignHeap initial).extra.foreign = some (a,o) ∧
      a ≠ ArrayScripts.arrayCtor ∧ a ≠ o ∧
      kind (foreignHeap initial) a = .array 1 ∧ kind (foreignHeap initial) o = .constructor := by
  exact ⟨rfl,_,_,rfl,by decide,by decide,rfl,rfl⟩

def callable (h : Realm) : V → Bool
  | .object i =>
    match entry i h.extra.methods with
    | some m => m.call
    | none => (directKind h i).constructible || (entry i h.extra.functions).isSome
  | _ => false

def allocateFunction (h : Realm) (arity : Nat) (code : Body) : ObjectId × Realm :=
  let (id,t) := h.allocate (routine ArrayScripts.functionProto arity)
  let (proto,u) := t.allocate (plainObject.put ctorKey (ctorDescriptor id))
  let fn := (routine ArrayScripts.functionProto arity).put prototypeKey (.data (.object proto) true false false)
  (id,register (u.setNode id fn) id code)

def freshArray (h : Realm) (size : Nat) : Option (Outcome State ObjectId) :=
  if size ≤ Arrays.maxLength then
    let (id,t) := h.allocate (Arrays.build (some ArrayScripts.arrayProto) size [])
    some (.normal id,mark t id)
  else some (raises h .range)

theorem range_error (h : Realm) {size : Nat} (bad : Arrays.maxLength < size) :
    freshArray h size = some (raises h .range) := by
  rw [freshArray,ite_eq_right (Nat.not_le_of_lt bad)]

theorem creates_array (h : Realm) {size : Nat} (ok : size ≤ Arrays.maxLength) :
    ∃ id t, freshArray h size = some (.normal id,t) ∧ h.node id = none ∧
      t.node id = some (Arrays.build (some ArrayScripts.arrayProto) size []) ∧
      id ∈ t.extra.arrays := by
  rw [freshArray,ite_eq_left ok]
  exact ⟨_,_,rfl,h.allocate_fresh (Arrays.build (some ArrayScripts.arrayProto) size []),
    h.node_allocate (Arrays.build (some ArrayScripts.arrayProto) size []),.head _⟩

end JsProof.Test262.SpeciesScripts
