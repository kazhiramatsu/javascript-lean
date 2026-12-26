import ObjectAccess
import Test262ClassSyntax

/- ECMA-262 (2025) 6.2.12 and 7.3.26–31. The unmodified host permits
   adding private elements. A name is indexed by its declaring constructor
   and the decoded identifier. Public property lookup never consults this
   table, and private lookup never consults a prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

structure Address where
  receiver : ObjectId
  owner : ObjectId
  label : String
  deriving Repr, DecidableEq

inductive Slot where
  | field (v : Datum)
  | method (id : ObjectId)
  | getter (id : ObjectId)
  | setter (id : ObjectId)
  | accessor (getter setter : ObjectId)
  deriving Repr, DecidableEq

structure Code where
  owner : ObjectId
  body : Body
  deriving Repr

structure Activation where
  owner : ObjectId
  receiver : ObjectId
  arg : Datum
  body : GeneratorBody
  deriving Repr

inductive IteratorState where
  | suspendedStart (a : Activation)
  | executing
  | suspendedYield (a : Activation)
  | completed
  deriving Repr

structure Layer where
  owner : ObjectId
  methods : List (String × Slot) := []
  fields : List Field := []
  deriving Repr

structure Installed where
  ctor : ObjectId
  proto : ObjectId
  layers : List Layer
  deriving Repr

structure Memory where
  slots : List (Address × Slot) := []
  functions : List (ObjectId × Code) := []
  generators : List (ObjectId × (ObjectId × GeneratorBody)) := []
  iterators : List (String × ObjectId) := []
  states : List (ObjectId × IteratorState) := []
  classes : List (String × Installed) := []
  locals : List (String × ObjectId) := []
  cell : Datum := .undef
  errorClass : Option (ObjectId × ObjectId) := none
  deriving Repr

abbrev Store := Heap Memory
abbrev Computed := Outcome Memory Datum
abbrev Apply := ObjectId → ObjectId → Datum → Store → Option Computed

def empty : Store := {extra := {}}

def lookup {A B : Type} [DecidableEq A] (a : A) : List (A × B) → Option B
  | [] => none
  | (k,v) :: rest => if a = k then some v else lookup a rest

def findSlot (h : Store) (a : Address) := lookup a h.extra.slots

-- Later updates shadow old entries. No operation removes a private slot.
def putSlot (h : Store) (a : Address) (s : Slot) : Store :=
  {h with extra := {h.extra with slots := (a,s)::h.extra.slots}}

def install (h : Store) (a : Address) (s : Slot) : Outcome Memory Unit :=
  match findSlot h a with
  | some _ => (.typeError,h)
  | none => (.normal (),putSlot h a s)

def privateRead (applyFn : Apply) (h : Store) (a : Address) : Option Computed :=
  match findSlot h a with
  | none | some (.setter _) => some (.typeError,h)
  | some (.field v) => some (.normal v,h)
  | some (.getter id) | some (.accessor id _) => applyFn id a.receiver .undef h
  | some (.method _) => none  -- Function-valued results are outside Datum.

def privateWrite (applyFn : Apply) (h : Store) (a : Address) (v : Datum) : Option Computed :=
  match findSlot h a with
  | none | some (.method _) | some (.getter _) => some (.typeError,h)
  | some (.field _) => some (.normal v,putSlot h a (.field v))
  | some (.setter id) | some (.accessor _ id) => do
    let out ← applyFn id a.receiver v h
    return out.map (fun _ => v)

def privateCall (applyFn : Apply) (h : Store) (a : Address) (v : Datum) : Option Computed :=
  match findSlot h a with
  | some (.method id) => applyFn id a.receiver v h
  | some (.getter id) | some (.accessor id _) => do
    -- All successfully modelled getter results are primitive, hence
    -- non-callable. Keep effects even for an abrupt completion.
    let out ← applyFn id a.receiver .undef h
    out.bind (fun _ next => some (.typeError,next))
  | _ => some (.typeError,h)

theorem find_put (h : Store) (a : Address) (s : Slot) :
    findSlot (putSlot h a s) a = some s := by
  simp only [findSlot, putSlot, lookup, ite_true]

theorem find_other (h : Store) {a b : Address} (ne : a ≠ b) (s : Slot) :
    findSlot (putSlot h b s) a = findSlot h a := by
  simp only [findSlot, putSlot, lookup, ite_eq_right ne]

theorem different_class (h : Store) (receiver owner other : ObjectId) (label : String)
    (distinct : owner ≠ other) (s : Slot) :
    findSlot (putSlot h ⟨receiver,other,label⟩ s) ⟨receiver,owner,label⟩ =
      findSlot h ⟨receiver,owner,label⟩ :=
  find_other h (fun eq => distinct (congrArg Address.owner eq)) s

theorem different_receiver (h : Store) (receiver other owner : ObjectId) (label : String)
    (distinct : receiver ≠ other) (s : Slot) :
    findSlot (putSlot h ⟨other,owner,label⟩ s) ⟨receiver,owner,label⟩ =
      findSlot h ⟨receiver,owner,label⟩ :=
  find_other h (fun eq => distinct (congrArg Address.receiver eq)) s

theorem no_prototype (h : Store) (a : Address) (nodes : List Object) :
    findSlot {h with nodes := nodes} a = findSlot h a := rfl

theorem not_property (h : Store) (a : Address) (s : Slot) (id : ObjectId)
    (key : Key) (fuel : Nat) :
    search (putSlot h a s) id key fuel = search h id key fuel := by
  induction fuel generalizing id with
  | zero => rfl
  | succ n ih =>
    have atId : (putSlot h a s).node id = h.node id := rfl
    simp only [search, atId]
    cases h.node id with
    | none => rfl
    | some obj =>
      cases own : obj.own key with
      | some => simp only [own]
      | none =>
        simp only [own]
        cases hp : obj.prototype with
        | none => rfl
        | some parent => exact ih parent

theorem wrong_brand (f : Apply) (h : Store) (a : Address) (v : Datum)
    (missing : findSlot h a = none) :
    privateRead f h a = some (.typeError,h) ∧
    privateWrite f h a v = some (.typeError,h) ∧
    privateCall f h a v = some (.typeError,h) := by
  simp only [privateRead, privateWrite, privateCall, missing, and_self]

theorem field_roundtrip (f : Apply) (h : Store) (a : Address) (old v : Datum)
    (field : findSlot h a = some (.field old)) :
    privateWrite f h a v = some (.normal v,putSlot h a (.field v)) ∧
    privateRead f (putSlot h a (.field v)) a = some (.normal v,putSlot h a (.field v)) := by
  simp only [privateWrite, privateRead, field, find_put, and_self]

theorem method_readonly (f : Apply) (h : Store) (a : Address) (id : ObjectId) (v : Datum)
    (method : findSlot h a = some (.method id)) :
    privateWrite f h a v = some (.typeError,h) ∧
    privateCall f h a v = f id a.receiver v h := by
  simp only [privateWrite, privateCall, method, and_self]

theorem getter_receiver (f : Apply) (h : Store) (a : Address) (id : ObjectId)
    (getter : findSlot h a = some (.getter id)) :
    privateRead f h a = f id a.receiver .undef h := by
  rw [privateRead,getter]

theorem setter_receiver (f : Apply) (h : Store) (a : Address) (id : ObjectId) (v : Datum)
    (setter : findSlot h a = some (.setter id)) (out : Outcome Memory Datum)
    (call : f id a.receiver v h = some out) :
    privateWrite f h a v = some (out.map (fun _ => v)) := by
  simp only [privateWrite,setter,call]
  rfl

end JsProof.Test262.Classes
