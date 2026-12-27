import ObjectDeleteSuper

/-!
ECMA-262 2025 §§13.3.7.1–3 and 6.2.5.5–7. Capture this and the
base before converting the name. Reading returns a reference with the
converted Key for subsequent compound writes and updates.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SuperRef
open Values

open Compound (chain Flow chain_iff setResult)
open Compound.Property (Hooks Expression)
variable {S : Type}

structure Pending where
  base : Value
  name : Value
  receiver : Value
  deriving Repr

structure Location where
  base : Value
  key : Key
  receiver : Value
  deriving Repr

def resolve (home : ObjectId) (receiver index : Expression S) (h : Heap S) :
    Option (Outcome S Pending) :=
  chain (receiver h) fun self t =>
    chain (Assignment.Super.resolve home index t) fun raw u =>
      some (.normal ⟨raw.1,raw.2,self⟩,u)

def read (ops : Hooks S) (h : Heap S) (ref : Pending) : Option (Outcome S (Location × Value)) :=
  chain (Lineage.coerce ops.realm h ref.base) fun obj t =>
    chain (Compound.Property.key ops t ref.name) fun k u =>
      chain (Objects.get ops.calls u obj k ref.receiver u.nodes.length) fun v w =>
        some (.normal (⟨ref.base,k,ref.receiver⟩,v),w)

def evaluate (ops : Hooks S) (home : ObjectId) (receiver index : Expression S) : Expression S :=
  fun h => chain (resolve home receiver index h) fun ref t =>
    chain (read ops t ref) fun result u => some (.normal result.2,u)

def call (ops : Hooks S) (home : ObjectId) (receiver index : Expression S)
    (invoke : Heap S → Value → Value → Option (Outcome S Value)) : Expression S :=
  fun h => chain (resolve home receiver index h) fun ref t =>
    chain (read ops t ref) fun result u => invoke u result.2 result.1.receiver

variable {ops : Hooks S} {home : ObjectId} {receiver index : Expression S}
  {h t u w : Heap S} {ref : Pending} {loc : Location} {e v : Value}

theorem resolved : resolve home receiver index h = some (.normal ref,u) ↔
    ∃ t o, receiver h = some (.normal ref.receiver,t) ∧
      index t = some (.normal ref.name,u) ∧ u.node home = some o ∧
      ref.base = Prototypes.encode o.prototype := by
  unfold resolve chain
  constructor
  · intro ok
    obtain ⟨⟨status,t⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    cases status <;> try cases ok
    obtain ⟨⟨result,_⟩,second,ok⟩ := Assign.bind_some_iff.mp ok
    cases result <;> cases ok
    obtain ⟨_,o,key,node,rfl⟩ := Assignment.Super.resolved.mp second
    exact ⟨t,o,first,key,node,rfl⟩
  · rintro ⟨t,o,first,key,node,base⟩
    cases ref
    dsimp only at *
    cases base
    exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr
      ⟨_,Assignment.Super.resolved.mpr ⟨_,o,key,node,rfl⟩,rfl⟩⟩

theorem deletion : resolve home receiver index h = some (.normal ref,u) ↔
    Deletion.superRef (E := Unit) home receiver index h =
      some (.normal (.inherited ref.base ref.name ref.receiver),u) :=
  resolved.trans Deletion.normal_super.symm

theorem uninitialized (bad : receiver h = some (.throwValue e,t)) :
    resolve home receiver index h = some (.throwValue e,t) := by
  rw [resolve,bad];rfl

theorem key_raised {self : Value} (ready : receiver h = some (.normal self,t))
    (bad : index t = some (.throwValue e,u)) :
    resolve home receiver index h = some (.throwValue e,u) := by
  have abrupt : Assignment.Super.resolve home index t = some (.throwValue e,u) := by
    rw [Assignment.Super.resolve,bad];rfl
  rw [resolve,ready]
  change chain (Assignment.Super.resolve home index t) _ = _
  rw [abrupt];rfl

def Read (ops : Hooks S) (h : Heap S) (ref : Pending) : Outcome S (Location × Value) → Prop :=
  Flow (Lineage.coerce ops.realm h ref.base) fun obj t =>
    Flow (Compound.Property.key ops t ref.name) fun k u =>
      Flow (Objects.get ops.calls u obj k ref.receiver u.nodes.length) fun value z out =>
        (.normal (⟨ref.base,k,ref.receiver⟩,value),z) = out

theorem read_iff {out : Outcome S (Location × Value)} :
    read ops h ref = some out ↔ Read ops h ref out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ =>
    chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff

theorem normal_read :
    read ops h ref = some (.normal (loc,v),w) ↔
      ∃ obj t k u, Lineage.coerce ops.realm h ref.base = some (.normal obj,t) ∧
        Compound.Property.key ops t ref.name = some (.normal k,u) ∧
        Get ops.calls u obj k ref.receiver u.nodes.length (.normal v,w) ∧
        loc = ⟨ref.base,k,ref.receiver⟩ := by
  rw [read_iff]
  constructor
  · intro ok
    cases ok with
    | normal obj next =>
      cases next with
      | normal prop next =>
        cases next with
        | normal get eq =>
          cases eq
          exact ⟨_,_,_,_,obj,prop,get_iff.mpr get,rfl⟩
  · rintro ⟨_,_,_,_,obj,prop,get,rfl⟩
    exact .normal obj (.normal prop (.normal (get_iff.mp get) rfl))

theorem receiver_kept (ran : read ops h ref = some (.normal (loc,v),w)) :
    loc.receiver = ref.receiver ∧ loc.base = ref.base := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := normal_read.mp ran
  exact ⟨rfl,rfl⟩

end JsProof.Objects.SuperRef
