import ObjectSuperReference
import ObjectUpdate

/-!
Use the cached PropertyKey for a read-modify-write. Simple assignment
uses the still-unconverted name after the RHS. Class and ordinary object
methods have distinct strictness rules.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SuperRef
open Values

open Compound (chain Flow chain_iff setResult)
open Compound.Property (Hooks Expression)
variable {S : Type}

open Compound.Property (Operation)

def set (ops : Hooks S) (strict : Bool) (h : Heap S)
    (obj : ObjectId) (k : Key) (receiver v : Value) :=
  (Objects.set ops.calls h obj k v receiver h.nodes.length).map (setResult strict)

def write (ops : Hooks S) (strict : Bool) (h : Heap S) (loc : Location) (v : Value) :=
  chain (Lineage.coerce ops.realm h loc.base) fun obj t =>
    set ops strict t obj loc.key loc.receiver v

def put (ops : Hooks S) (strict : Bool) (h : Heap S) (ref : Pending) (v : Value) :=
  chain (Lineage.coerce ops.realm h ref.base) fun obj t =>
    chain (Compound.Property.key ops t ref.name) fun key u =>
      set ops strict u obj key ref.receiver v

def assignment (ops : Hooks S) (strict : Bool) (home : ObjectId)
    (receiver index rhs : Expression S) : Assignment.Actions S Pending where
  resolve := resolve home receiver index
  rhs h _ := rhs h
  write := put ops strict

def compound (ops : Hooks S) (strict : Bool) (home : ObjectId) (receiver index rhs : Expression S)
    (operation : Operation S) : Compound.Actions S Pending Location where
  resolve := resolve home receiver index
  read := read ops
  rhs h _ := rhs h
  apply := operation
  write := write ops strict

def update (ops : Hooks S) (strict : Bool) (home : ObjectId) (receiver index : Expression S)
    (arithmetic : Compound.Arithmetic S) (sum : Update.Sum) : Update.Actions S Pending Location where
  resolve := resolve home receiver index
  read := read ops
  arithmetic := arithmetic
  sum := sum
  write := write ops strict

def Sets (ops : Hooks S) (strict : Bool) (h : Heap S)
    (obj : ObjectId) (k : Key) (receiver v : Value) (out : Outcome S Unit) :=
  ∃ result, Set ops.calls h obj k v receiver h.nodes.length result ∧ setResult strict result = out

def Written (ops : Hooks S) (strict : Bool) (h : Heap S) (loc : Location) (v : Value) :=
  Flow (Lineage.coerce ops.realm h loc.base) fun obj t =>
    Sets ops strict t obj loc.key loc.receiver v

def Put (ops : Hooks S) (strict : Bool) (h : Heap S) (ref : Pending) (v : Value) :=
  Flow (Lineage.coerce ops.realm h ref.base) fun obj t =>
    Flow (Compound.Property.key ops t ref.name) fun key u =>
      Sets ops strict u obj key ref.receiver v

variable {ops : Hooks S} {strict : Bool} {h t : Heap S} {ref : Pending} {loc : Location}
  {v self e : Value} {obj home : ObjectId} {k : Key} {out : Outcome S Unit}
  {receiver index rhs : Expression S}

theorem set_iff : set ops strict h obj k self v = some out ↔ Sets ops strict h obj k self v out := by
  constructor
  · intro ok
    obtain ⟨_,ran,eq⟩ := Assign.map_some ok
    exact ⟨_,Objects.set_iff.mpr ran,eq⟩
  · rintro ⟨_,ran,rfl⟩
    rw [set,Objects.set_iff.mp ran];rfl

theorem write_iff : write ops strict h loc v = some out ↔ Written ops strict h loc v out :=
  chain_iff fun _ _ _ => set_iff

theorem put_iff : put ops strict h ref v = some out ↔ Put ops strict h ref v out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => set_iff

theorem class_put (ops : Hooks S) (h : Heap S) (ref : Pending) (v : Value) :
    put ops true h ref v = Assignment.Super.write ops ref.receiver h (ref.base,ref.name) v := rfl

theorem no_second_key (ops : Hooks S) (strict : Bool) (h : Heap S) (loc : Location)
    (v : Value) (convert : Heap S → Value → Option (Outcome S Key)) :
    write {ops with toKey := convert} strict h loc v = write ops strict h loc v := rfl

theorem uninitialized_get (bad : receiver h = some (.throwValue e,t)) :
    evaluate ops home receiver index h = some (.throwValue e,t) := by
  rw [evaluate,uninitialized bad];rfl

theorem uninitialized_put (bad : receiver h = some (.throwValue e,t)) :
    Assignment.run (assignment ops strict home receiver index rhs) h = some (.throwValue e,t) :=
  Assignment.run_iff.mpr (.thrown (uninitialized bad))

theorem uninitialized_compound (bad : receiver h = some (.throwValue e,t))
    (op : Compound.Operator) (operation : Operation S) :
    Compound.run (compound ops strict home receiver index rhs operation) op h =
      some (.throwValue e,t) :=
  Compound.run_iff.mpr (.thrown (uninitialized bad))

theorem uninitialized_update (bad : receiver h = some (.throwValue e,t))
    (op : Update.Operation) (arithmetic : Compound.Arithmetic S) (sum : Update.Sum) :
    Update.run (update ops strict home receiver index arithmetic sum) op h =
      some (.throwValue e,t) := by
  rw [Update.run]
  dsimp only [update]
  rw [uninitialized bad];rfl

end JsProof.Objects.SuperRef
