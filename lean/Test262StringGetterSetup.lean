import Test262StringGetterOrder

/-! A fresh object is allocated before its property definitions.
Each getter has an identity in the same heap as the object. Data
fields and accessors are defined in source order without calling
any of the captured bodies. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringGetter
open Objects
open StringScripts (Member World)
open Values (Datum)

inductive Field where
  | data (member : Member)
  | getter (body : Getter)
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Key × Field)

structure Subject where
  counters : List String
  name : String
  fields : Fields
  deriving Repr, Lean.ToExpr

structure Realm where
  heap : World
  table : Table

def make (r : Realm) : Field → Option (Descriptor × Realm)
  | .data member => do
    let (d,h) ← StringScripts.field member r.heap
    return (d,⟨h,r.table⟩)
  | .getter body =>
    let (j,t) := r.heap.allocate {}
    some (.accessor (some j) none true true,⟨t,(j,body) :: r.table⟩)

def install (i : ObjectId) (r : Realm) (k : Key) (field : Field) : Option Realm := do
  let (d,t) ← make r field
  let o ← t.heap.node i
  if o.extensible && (o.own k).isNone then
    return {t with heap := t.heap.setNode i (o.put k d)}
  else none

def extend (i : ObjectId) (r : Realm) : Fields → Option Realm
  | [] => some r
  | (k,f) :: tail => (install i r k f).bind fun t => extend i t tail

def counters (names : List String) : StringScripts.Program :=
  names.map (fun name => .bind name true (.simple (.atom (.datum (.number .posZero)))))

def declare (s : Subject) : Option Realm := do
  let h ← StringScripts.run StringForm.library StringScripts.initial (counters s.counters)
  let (i,u) := h.allocate (StringScripts.proto 0)
  let t ← extend i ⟨u,[]⟩ s.fields
  guard (t.heap.extra.binding s.name).isNone
  return {t with heap.extra.locals := ⟨s.name,.object i,false⟩ :: t.heap.extra.locals}

def Installed (i : ObjectId) (r : Realm) (k : Key) (f : Field) (u : Realm) :=
  ∃ d t o, make r f = some (d,t) ∧ t.heap.node i = some o ∧
    o.extensible = true ∧ o.own k = none ∧
    u = {t with heap := t.heap.setNode i (o.put k d)} ∧
    u.heap.node i = some (o.put k d) ∧ (o.put k d).own k = some d

inductive Defined (i : ObjectId) : Realm → Fields → Realm → Prop where
  | empty : Defined i r [] r
  | next : Installed i r k f t → Defined i t tail u → Defined i r ((k,f) :: tail) u

def Declared (s : Subject) (r : Realm) : Prop :=
  ∃ h i u t, StringScripts.Runs StringForm.library StringScripts.initial (counters s.counters) h ∧
    h.allocate (StringScripts.proto 0) = (i,u) ∧
    Defined i ⟨u,[]⟩ s.fields t ∧ (t.heap.extra.binding s.name).isNone = true ∧
    r = {t with heap.extra.locals := ⟨s.name,.object i,false⟩ :: t.heap.extra.locals} ∧
    r.heap.extra.read s.name = some (.object i)

theorem installed (ok : install i r k f = some u) : Installed i r k f u := by
  obtain ⟨⟨d,t⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,found,finish⟩ := Assign.bind_some_iff.mp rest
  split at finish
  next yes =>
    obtain ⟨ext,empty⟩ := Bool.and_eq_true _ _ |>.mp yes
    cases finish
    exact ⟨d,t,o,created,found,ext,Option.isNone_iff_eq_none.mp empty,rfl,
      Heap.node_setNode found _,Object.own_put ..⟩
  next => cases finish

theorem defined (ok : extend i r props = some u) : Defined i r props u := by
  induction props generalizing r with
  | nil => cases ok;exact .empty
  | cons pair rest ih =>
    obtain ⟨k,f⟩ := pair
    obtain ⟨t,step,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (installed step) (ih tail)

theorem read_local (h : World) (name : String) (v : Objects.Value) :
    ({h.extra with locals := ⟨name,v,false⟩ :: h.extra.locals} : StringScripts.State).read name =
      some v := by
  rw [StringScripts.State.read,StringScripts.State.binding]
  dsimp only
  rw [List.find?_cons]
  have eq : (name == name) = true := decide_eq_true rfl
  dsimp only
  rw [eq]
  rfl

theorem declared (ok : declare s = some r) : Declared s r := by
  obtain ⟨h,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,props,next⟩ := Assign.bind_some_iff.mp rest
  cases available : (t.heap.extra.binding s.name).isNone with
  | false => rw [available] at next;cases next
  | true =>
    rw [available] at next
    cases next
    exact ⟨h,_,_,t,StringScripts.runs ready,rfl,defined props,available,rfl,read_local _ _ _⟩

end JsProof.Test262.StringGetter
