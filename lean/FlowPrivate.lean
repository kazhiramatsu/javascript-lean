import FlowWorld

/-!
PrivateElementFind, PrivateFieldAdd, PrivateMethodOrAccessorAdd, PrivateGet
and PrivateSet. Each class evaluation creates one private environment.
Checks use the *actual* object and its own internal slots. Ordinary property
descriptors, prototypes and extensibility are immaterial to this lookup.
The default host allows all private elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand

def lookup (a : Address) : List (Address × Slot) → Option Slot
  | [] => none
  | (k,v) :: rest => if a = k then some v else lookup a rest

def find (h : Heap) (a : Address) := lookup a h.extra.privateSlots

def put (h : Heap) (a : Address) (v : Slot) : Heap :=
  {h with extra := {h.extra with privateSlots := (a,v) :: h.extra.privateSlots}}

/-- The private environment of a class is active during computed keys,
including keys preceding the declaration. A nested class can shadow it. -/
def owner (name : String) : Action Nat :=
  .read fun s =>
    match Env.find ("#" ++ name) s.frames with
    | some ⟨_,.direct (.object id),false⟩ => Act.pure id
    | _ => .blocked "unresolved private name"

def inspect {α : Type} (a : Address) (k : World → Option Slot → Action α) : Action α :=
  .read fun s =>
    match s.heap.node a.receiver with
    | none => .blocked "invalid private receiver"
    | some _ => k s (find s.heap a)

def install (a : Address) (slot : Slot) : Action Unit :=
  inspect a fun s found =>
    match found with
    | some _ => Act.stop .typeError
    | none => .write {s with heap := put s.heap a slot} (Act.pure ())

def installAll (id target : Nat) : List (String × Slot) → Action Unit
  | [] => Act.pure ()
  | (name,slot) :: rest =>
    Act.bind (install ⟨target,id,name⟩ slot) fun _ => installAll id target rest

def readAt (a : Address) : Action Val :=
  inspect a fun _ found =>
    match found with
    | none | some (.accessor none _) => Act.stop .typeError
    | some (.field v) => Act.pure v
    | some (.method id) => Act.pure (.object id)
    | some (.accessor (some id) _) => .send (.invoke id (.object a.receiver) [])

def writeAt (a : Address) (v : Val) : Action Val :=
  inspect a fun s found =>
    match found with
    | none | some (.method _) | some (.accessor _ none) => Act.stop .typeError
    | some (.field _) => .write {s with heap := put s.heap a (.field v)} (Act.pure v)
    | some (.accessor _ (some id)) =>
      Act.bind (.send (.invoke id (.object a.receiver) [v])) fun _ => Act.pure v

def read (base : Val) (id : Nat) (name : String) : Action Val :=
  match base with
  | .object receiver => readAt ⟨receiver,id,name⟩
  | _ => Act.stop .typeError

def write (base : Val) (id : Nat) (name : String) (v : Val) : Action Val :=
  match base with
  | .object receiver => writeAt ⟨receiver,id,name⟩ v
  | _ => Act.stop .typeError

def has (base : Val) (id : Nat) (name : String) : Action Val :=
  match base with
  | .object receiver =>
    inspect ⟨receiver,id,name⟩ fun _ found => Act.pure (flag found.isSome)
  | _ => Act.stop .typeError

end JsProof.Flow.Brand
