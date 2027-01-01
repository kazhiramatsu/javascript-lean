import FlowTemporalWrongBody
import FlowTemporalShiftSeriesRealm

/-!
Obtain each special sample from the actual Temporal namespace. The
constructor identity is determined by the descriptor value. A prototype
sample additionally checks its constructor's own, fixed prototype slot.
Fresh symbols and empty bags affect different parts of the world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalShiftSeriesComposition (descriptor_step)
open TemporalWorld (objectAt objectAt_iff)
open TemporalFutureComposition (Growth unchanged push)
variable {family : Family} {sample : Sample}

def constructorId (r : Realm) (family : Family) : Code S ObjectId :=
  (objectAt r.root (key family.name)).bind fun ctor =>
    seq (TemporalShiftSeriesComposition.descriptor r.root (key family.name)
      (.data (.object ctor) true false true)) (.done ctor)

theorem constructor_iff :
    Runs sys (constructorId r family) w ctor t ↔
    TemporalBuiltin.ValueSlot w.heap r.root family.name ctor ∧ w = t := by
  rw [constructorId,Runs.bind_iff]
  constructor
  · rintro ⟨i,_,seen,rest⟩
    obtain ⟨_,rfl⟩ := objectAt_iff.mp seen
    obtain ⟨field,done⟩ := descriptor_step.mp rest
    cases done
    exact ⟨field,rfl⟩
  · rintro ⟨field,rfl⟩
    exact ⟨_,_,objectAt_iff.mpr ⟨IntrinsicOwn.HasSlot.read field,rfl⟩,
      descriptor_step.mpr ⟨field,.done⟩⟩

def make (r : Realm) : Sample → Code S V
  | .scalar d => .done (.primitive d)
  | .symbol => TemporalTypesComposition.fresh
  | .empty => (TemporalFields.build r []).bind fun i => .done (.object i)
  | .constructorOf f =>
    (constructorId r f).bind fun i => seq (ensure (r.calls i)) (.done (.object i))
  | .prototypeOf f =>
    (constructorId r f).bind fun i =>
      seq (TemporalShiftSeriesComposition.descriptor i (key "prototype")
        (.data (.object (r.prototype f)) false false false)) (.done (.object (r.prototype f)))

theorem make_iff : Runs sys (make r sample) w x t ↔ Make r w sample x t := by
  constructor
  · intro run
    cases sample with
    | scalar => cases run; exact .scalar
    | symbol =>
      rw [make,TemporalTypesComposition.fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff] at run
      obtain ⟨rfl,rfl⟩ := run
      exact .symbol
    | empty =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp run
      cases done
      exact .empty (TemporalFields.build_iff.mp made)
    | constructorOf =>
      obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨field,rfl⟩ := constructor_iff.mp seen
      obtain ⟨callable,done⟩ := test_step.mp rest
      cases done
      exact .constructorOf field callable
    | prototypeOf =>
      obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨field,rfl⟩ := constructor_iff.mp seen
      obtain ⟨property,done⟩ := descriptor_step.mp rest
      cases done
      exact .prototypeOf field property
  · intro ok
    cases ok with
    | scalar => exact .done
    | symbol => exact .read (.write .done)
    | empty made => exact Runs.bind_iff.mpr ⟨_,_,TemporalFields.build_iff.mpr made,.done⟩
    | constructorOf field callable =>
      exact Runs.bind_iff.mpr ⟨_,_,constructor_iff.mpr ⟨field,rfl⟩,test_step.mpr ⟨callable,.done⟩⟩
    | prototypeOf field prop =>
      exact Runs.bind_iff.mpr ⟨_,_,constructor_iff.mpr ⟨field,rfl⟩,descriptor_step.mpr ⟨prop,.done⟩⟩

def objects : Sample → Nat
  | .empty => 1
  | _ => 0

def symbols : Sample → Nat
  | .symbol => 1
  | _ => 0

theorem sample_growth (made : Make r w sample x t) : Growth w t (objects sample) (symbols sample) := by
  cases made with
  | scalar | constructorOf | prototypeOf => exact unchanged _
  | symbol => exact ⟨⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,rfl,rfl⟩
  | empty h =>
    obtain ⟨_,_,rfl⟩ := h
    exact push _ _ _

end JsProof.Test262.TemporalWrongComposition
