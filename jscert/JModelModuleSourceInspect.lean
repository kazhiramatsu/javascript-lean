import JModelModuleSourceSlot
import Test262ModuleSourceAwait

/-!
The fulfilled value is inspected in the supplied source realm. The
two prototype edges are ordinary heap lookups. Compare their endpoint
to the actual property read from the abstract constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceInspect
open Test262 Test262.ModuleSourceAwait
open ModuleSourceRealm (realm typeName abstractCtor moduleObject abstractProto wasmProto)
open SourceSlots (Machine)
open GeneratorMeta (key)
open Flow (Runs)
open Objects (ObjectId)
open Objects.Assign (bind_some_iff)
variable {sys : Machine} {id mid base : ObjectId} {ty : Values.Text}

theorem eqBit (n m : Objects.ObjectId) : (n == m) = decide (n = m) := rfl

theorem guard_ok {b : Bool} {r : Unit} (h : (guard b : Option Unit) = some r) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

def Read (sys : Machine) (id : ObjectId) (ty : Values.Text) (mid base : ObjectId) :=
  (realm.node id).map Objects.Object.prototype = some (some mid) ∧
    (realm.node mid).map Objects.Object.prototype = some (some base) ∧
    (∃ t, Runs sys (SourceSlots.read abstractCtor (key "prototype")) realm
      (.normal (.object base)) t) ∧ ty = typeName id

theorem read_iff : Read sys id ty mid base ↔ observed id = some (ty,mid,base) := by
  unfold observed
  constructor
  · rintro ⟨concrete,abstract,⟨_,looked⟩,rfl⟩
    refine bind_some_iff.mpr ⟨_,concrete,?_⟩
    refine bind_some_iff.mpr ⟨_,abstract,?_⟩
    refine bind_some_iff.mpr ⟨_,Objects.get_iff.mp (SourceSlots.read_iff.mp looked),?_⟩
    exact bind_some_iff.mpr ⟨(),by rw [eqBit,decide_eq_true (show base = base from rfl)];rfl,rfl⟩
  · intro ok
    obtain ⟨one,concrete,ok⟩ := bind_some_iff.mp ok
    cases one with
    | none => cases ok
    | some a =>
      obtain ⟨two,abstract,ok⟩ := bind_some_iff.mp ok
      cases two with
      | none => cases ok
      | some b =>
        obtain ⟨⟨reply,t⟩,looked,ok⟩ := bind_some_iff.mp ok
        cases reply with
        | normal v =>
          cases v with
          | object target =>
            obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
            cases ok
            have eq : base = target := of_decide_eq_true (guard_ok same)
            subst target
            exact ⟨concrete,abstract,⟨t,SourceSlots.read_iff.mpr (Objects.get_iff.mpr looked)⟩,rfl⟩
          | _ => cases ok
        | _ => cases ok

theorem type_iff (sys : Machine) :
    Read sys moduleObject ty wasmProto abstractProto ↔ ty = GeneratorMeta.ascii "object" := by
  rw [read_iff]
  have atObject : observed moduleObject =
      some (GeneratorMeta.ascii "object",wasmProto,abstractProto) := rfl
  rw [atObject]
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem inheritance (sys : Machine) :
    Runs sys (SourceSlots.read abstractCtor (key "prototype")) realm
      (.normal (.object abstractProto)) realm ∧
    Objects.Reach realm moduleObject abstractProto ∧ wasmProto ≠ abstractProto := by
  have valid := ModuleSourceBinding.instanceOf
  exact ⟨SourceSlots.read_iff.mpr valid.prototype,valid.chain,by decide⟩

end JsProof.JSCert.Registered.SourceInspect
