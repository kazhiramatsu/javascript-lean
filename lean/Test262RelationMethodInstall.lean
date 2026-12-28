import Test262RelationMethodRealm

/-!
Method assignment uses [[Set]]. A getter declaration uses complete descriptor validation with only the get field supplied. Each new function has a fresh identity even when a prior method is replaced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

def register (h : Store) (code : Code) : Store :=
  let (_,t) := h.allocate {prototype := some 10}
  {t with extra := {t.extra with code := (h.nodes.length,code)::h.extra.code}}

def fields (fn : ObjectId) : Properties.Fields := {getter := some (some fn)}

def accessor (h : Store) (i : ObjectId) (k : Key) (fn : ObjectId) : Option Store := do
  let node ← h.node i
  let next ← Properties.define node k (fields fn)
  pure (h.setNode i next)

def assignment (h : Store) (i : ObjectId) (k : Key) (v : V) : Option Store := do
  let (.normal true,t) ← set callback h i k v (.object i) h.nodes.length | none
  pure t

def prepare (h : Store) (subject : Target) : Definition → Option Store
  | .data v => assignment h (targetId subject) (targetKey subject) (.primitive v)
  | .callable c =>
    let withCode := register h c
    match c with
    | .getter .. => accessor withCode (targetId subject) (targetKey subject) h.nodes.length
    | _ => assignment withCode (targetId subject) (targetKey subject) (.object h.nodes.length)

def Accessor (h : Store) (i : ObjectId) (k : Key) (fn : ObjectId) (t : Store) :=
  ∃ o next, h.node i = some o ∧ Properties.Applied o k (fields fn) next ∧
    t = h.setNode i next

def Assigned (h : Store) (i : ObjectId) (k : Key) (v : V) (t : Store) :=
  Set callback h i k v (.object i) h.nodes.length (.normal true,t)

def Installed (h : Store) (subject : Target) (d : Definition) (t : Store) :=
  let i := targetId subject
  let k := targetKey subject
  match d with
  | .data v => Assigned h i k (.primitive v) t
  | .callable c => match c with
    | .getter .. => Accessor (register h c) i k h.nodes.length t
    | _ => Assigned (register h c) i k (.object h.nodes.length) t

theorem accessor_iff {h i k fn t} : accessor h i k fn = some t ↔ Accessor h i k fn t := by
  constructor
  · intro done
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp done
    obtain ⟨next,applied,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    exact ⟨o,next,node,Properties.define_iff.mp applied,rfl⟩
  · rintro ⟨o,next,node,applied,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,node,Assign.bind_some_iff.mpr ⟨_,Properties.define_iff.mpr applied,rfl⟩⟩

theorem assignment_iff {h i k v t} : assignment h i k v = some t ↔ Assigned h i k v t := by
  constructor
  · intro done
    obtain ⟨⟨r,s⟩,write,ok⟩ := Assign.bind_some_iff.mp done
    cases r with
    | normal b => cases b <;> cases ok; exact set_iff.mpr write
    | _ => cases ok
  · intro written
    exact Assign.bind_some_iff.mpr ⟨_,set_iff.mp written,rfl⟩

theorem prepare_iff {h subject d t} : prepare h subject d = some t ↔ Installed h subject d t := by
  cases d with
  | data => exact assignment_iff
  | callable code =>
    cases code with
    | getter => exact accessor_iff
    | _ => exact assignment_iff

theorem fresh_code (h : Store) (c : Code) :
    h.node h.nodes.length = none ∧
    (register h c).node h.nodes.length = some {prototype := some 10} :=
  ⟨h.allocate_fresh {prototype := some 10},h.node_allocate {prototype := some 10}⟩

end JsProof.Test262.RelationMethod
