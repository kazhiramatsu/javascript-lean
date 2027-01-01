import FlowClassReflectStart
import FlowClassOrdinarySet
import FlowClassRemove
import ObjectReflectOrdinary

/-! Ordinary methods retain Boolean failure, pass the explicit receiver
    to accessors, and allocate a fresh descriptor for an own property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.Reflected
open Objects (Heap Key ObjectId SymbolId Calls Outcome)
open Objects.Reflection (Action Method Ops)
open Effect (Implements)
open ObjectEffect (Code next chain)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open Objects.Reflection (boolResult)

def flagged (op : Code S Q R Bool) : Code S Q R Objects.Value :=
  Coercion.transform op (Outcome.map Objects.Reflection.Trap.flag)

theorem flag_iff {op : Code S Q R Bool} {ref : ObjectEffect.Operation S Bool}
    (ok : Implements sys op ref) :
    Implements sys (flagged op) (fun s => boolResult (ref s)) :=
  ObjectEffect.map ok _

def ordinary (root : ObjectId) (fire : Dispatcher S Q R) (i : ObjectId) :
    Action → Code S Q R Objects.Value
  | .define k d => DescriptorEffect.apply .reflect i k d
  | .erase k => flagged (OrdinaryAccess.remove i k)
  | .read k r => .read fun s => OrdinaryAccess.get fire i k r s.nodes.length
  | .own k => .read fun s =>
    match s.node i with
    | none => .blocked "unknown target"
    | some o =>
      let pair := Objects.Reflection.describe root s (o.own k)
      .write pair.2 (.done pair.1)
  | .prototype => .read fun s =>
    match s.node i with
    | none => .blocked "unknown target"
    | some o => .done (.normal (Objects.Prototypes.encode o.prototype))
  | .has k => .read fun s =>
    (OrdinaryAccess.lookup i k s.nodes.length).bind fun hit =>
      .done (.normal (Objects.Reflection.Trap.flag hit.isSome))
  | .extensible => .read fun s =>
    match s.node i with
    | none => .blocked "unknown target"
    | some o => .done (.normal (Objects.Reflection.Trap.flag o.extensible))
  | .prevent => .read fun s =>
    match s.node i with
    | none => .blocked "unknown target"
    | some o => .write (s.setNode i (Objects.Integrity.close o))
      (.done (.normal (Objects.Reflection.Trap.flag true)))
  | .write k v r => .read fun s => flagged (OrdinaryAccess.set fire i k v r s.nodes.length)

variable {fire : Dispatcher S Q R} {call : Calls S}

theorem ordinary_iff (ok : Dispatches sys fire call) (root i a) :
    Implements sys (ordinary root fire i a) (fun s => Objects.Reflection.ordinary root call s i a) := by
  intro s out t
  cases a with
  | read k r =>
    rw [ordinary,Runs.read_iff]
    exact OrdinaryAccess.get_iff ok ..
  | write k v r =>
    rw [ordinary,Runs.read_iff]
    exact flag_iff (OrdinaryAccess.set_iff ok ..)
  | define k d =>
    rw [ordinary,DescriptorEffect.apply_iff]
    dsimp only [Objects.Reflection.ordinary,Objects.Properties.applyOne,Objects.Integrity.ordinary]
    cases s.node i with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases Objects.Properties.define o k d <;> rfl
  | erase k =>
    rw [ordinary,flag_iff (OrdinaryAccess.remove_iff i k)]
    dsimp only [Objects.Reflection.ordinary,Test262.Properties.delete,Objects.Deletion.remove]
    cases s.node i with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases o.own k with
      | none => rfl
      | some d => cases d.configurable <;> rfl
  | has k =>
    rw [ordinary,Runs.read_iff,Runs.bind_iff]
    dsimp only [Objects.Reflection.ordinary]
    constructor
    · rintro ⟨hit,m,ran,done⟩
      obtain ⟨seen,rfl⟩ := OrdinaryAccess.unchanged.mp ran
      cases done
      rw [seen]
      rfl
    · cases eq : Objects.search s i k s.nodes.length with
      | none => intro no; cases no
      | some v =>
        intro seen
        cases seen
        exact ⟨v,s,OrdinaryAccess.unchanged.mpr ⟨eq,rfl⟩,.done⟩
  | own k =>
    rw [ordinary,Runs.read_iff]
    dsimp only [Objects.Reflection.ordinary]
    cases s.node i with
    | none => exact Implements.blocked _
    | some o =>
      rw [Runs.write_iff]
      exact Implements.done _
  | prototype | extensible =>
    rw [ordinary,Runs.read_iff]
    dsimp only [Objects.Reflection.ordinary,Objects.Lineage.direct,Objects.Integrity.ordinary]
    cases s.node i with
    | none => exact Implements.blocked _
    | some o => exact Implements.done _
  | prevent =>
    rw [ordinary,Runs.read_iff]
    dsimp only [Objects.Reflection.ordinary,Objects.Integrity.ordinary]
    cases s.node i with
    | none => exact Implements.blocked _
    | some o =>
      rw [Runs.write_iff]
      exact Implements.done _

end JsProof.Flow.Reflected
