import Test262ClassArrayConstruct

/-!
Observations are ordinary data reads, including prototype traversal on a
missing index. GetOwnPropertyDescriptor creates a separate ordinary
object. A later change to the array cannot update its copied length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def read (h : World) (name : String) (k : Key) : Option V := do
  let .object id ← ObjectBox.lookup h name | none
  ObjectBox.read h id k

def Data (h : World) (id : ObjectId) (k : Key) (v : V) :=
  ObjectBox.read h id k = some v ∧
    Get plain.calls h id k (.object id) h.nodes.length (.normal v,h)

def Read (h : World) (name : String) (k : Key) (v : V) :=
  ∃ id, ObjectBox.lookup h name = some (.object id) ∧ Data h id k v

def snapshot (h : World) (name : String) : Option World := do
  let .object id ← ObjectBox.lookup h name | none
  let (.normal (.object j),t) ← IntrinsicOwn.getOwnDescriptor h id Brand.ordinary.prototype
    lengthKey | none
  return put t "arrDesc" (.object j)

def Snapshot (h : World) (name : String) (z : World) :=
  ∃ id j o d t, ObjectBox.lookup h name = some (.object id) ∧ h.node id = some o ∧
    o.own lengthKey = some d ∧
    IntrinsicOwn.getOwnDescriptor h id Brand.ordinary.prototype lengthKey =
      some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t Brand.ordinary.prototype j d ∧ z = put t "arrDesc" (.object j)

variable {h z : World} {x : String} {id : ObjectId} {k : Key} {v : V}

theorem data_iff : ObjectBox.read h id k = some v ↔ Data h id k v := by
  refine ⟨fun ok => ⟨ok,?_⟩,fun ok => ok.1⟩
  obtain ⟨hit,found,done⟩ := unpack ok
  cases hit with
  | none =>
    cases done
    exact ⟨_,search_iff.mpr found,.absent⟩
  | some r =>
    obtain ⟨_,d⟩ := r
    cases d <;> cases done
    exact ⟨_,search_iff.mpr found,.data⟩

theorem read_iff : read h x k = some v ↔ Read h x k v := by
  constructor
  · intro ok
    obtain ⟨a,receiver,ok⟩ := unpack ok
    cases a with
    | object _ => exact ⟨_,receiver,data_iff.mp ok⟩
    | _ => cases ok
  · rintro ⟨_,receiver,ok⟩
    exact repack receiver ok.1

theorem snapshot_iff : snapshot h x = some z ↔ Snapshot h x z := by
  constructor
  · intro ok
    obtain ⟨a,receiver,ok⟩ := unpack ok
    cases a with
    | object id =>
      obtain ⟨⟨c,_⟩,look,done⟩ := unpack ok
      cases c with
      | normal v =>
        cases v <;> cases done
        cases node : h.node id with
        | none => rw [IntrinsicOwn.getOwnDescriptor,node] at look;cases look
        | some o =>
          cases own : o.own lengthKey with
          | none => rw [IntrinsicOwn.missing node own] at look;cases look
          | some d =>
            obtain ⟨_,_,call,copy⟩ := IntrinsicOwn.returned node own Brand.ordinary.prototype
            rw [call] at look
            cases look
            exact ⟨_,_,_,_,_,receiver,node,own,call,copy,rfl⟩
      | _ => cases done
    | _ => cases ok
  · rintro ⟨_,_,_,_,_,receiver,_,_,call,_,rfl⟩
    exact repack receiver (repack call rfl)
end JsProof.Test262.ClassArray
