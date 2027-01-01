import JSourceCoercionRaw
import JExecutionIntro

/-! Instantiate both exact rule heads with raw witnesses. Configurable
attributes enable the declaration step, which still requires two child
derivations. The location comparison needs no children. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

theorem Binder.enabled {p : Binder.Decl} {old : Descriptor}
    (h : p.existing = Field.attr old) : p.guard ↔ old.configurable = true := by
  rw [Binder.Decl.guard,h,erase_eq]
  change op {} "attributes_configurable" [(Field.attr old).val] = yes ↔ _
  rw [Field.attr_val,routedCompute {} [.attr old] r96 (by simp [T.ok])]
  change flag old.configurable = flag true ↔ _
  exact Bits.flag_eq _ _

def Binder.replacement (c : Bool) :=
  Field.desc (Fields.full (.data .undef true true c))

theorem Binder.orders {p : Binder.Decl} {old : Descriptor} {c : Bool}
    (h : p.existing = Field.attr old) (bit : p.configurable.val = flag c)
    (children : List Judgment) :
    p.original children ↔ old.configurable = true ∧
      children = [p.define (Binder.replacement c),p.continueWith] := by
  have tag : Binder.packA (Binder.fresh p.configurable) = Binder.replacement c :=
    Binder.full_fields bit
  rw [Binder.Decl.original,Binder.enabled h]
  constructor
  · rintro ⟨ok,_,rfl,rfl⟩
    rw [tag]; exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨ok,_,rfl,by rw [tag]; rfl⟩

theorem Binder.active (cfg : Input) {p : Binder.Decl} {old : Descriptor} {c : Bool}
    (h : p.existing = Field.attr old) (bit : p.configurable.val = flag c)
    (configurable : old.configurable = true) :
    let children := [p.define (Binder.replacement c),p.continueWith]
    Typed.Family19 cfg p.head children ∧ Execution.Family19 cfg p.head children := by
  have witness := (Binder.orders h bit _).mpr ⟨configurable,rfl⟩
  have main := Binder.packed_Anew cfg ((Binder.Anew_iff p _).mpr witness)
  obtain ⟨guard,Anew,eq,_⟩ := witness
  have raw : Binder.packA Anew = Binder.replacement c := by rw [eq]; exact Binder.full_fields bit
  refine ⟨main,?_⟩
  change Execution.Family19 cfg p.head [p.define (Binder.replacement c),p.continueWith]
  rw [← raw]
  exact Execution.Family19.red_spec_binding_inst_function_decls_3_true p.start p.current
    p.ctx p.fd p.remaining p.strict p.fn p.configurable p.existing Anew
    p.intermediate p.result guard (congrArg Binder.packA eq)

theorem Binder.execute {cfg : Input} {p : Binder.Decl} {old : Descriptor} {c : Bool}
    (h : p.existing = Field.attr old) (bit : p.configurable.val = flag c)
    (configurable : old.configurable = true)
    (first : Execution.Derives cfg (p.define (Binder.replacement c)))
    (next : Execution.Derives cfg p.continueWith) :
    Execution.Derives cfg p.head :=
  Execution.two (.useFamily19 (Binder.active cfg h bit configurable).2) first next

theorem Binder.missing_field {b : E .t_bool} {c : Bool} (bit : b.val = flag c) :
    Field.desc {writable := some true,enumerable := some true,configurable := some c}
      ≠ Binder.packA (Binder.fresh b) := by
  rw [Binder.full_fields bit]
  intro eq
  have val := congrArg Fields.value (T.fields.inj (congrArg Subtype.val eq))
  cases val

def Binder.address (i : Nat) : E .t_object_loc := ⟨loc i,.objectId i⟩

theorem Binder.address_guard (i j : Nat) :
    Binder.packL (Binder.address i) = Binder.address j ↔ i = j := by
  constructor
  · intro h
    have e := Binder.location_injective (x := Binder.address i) (y := Binder.address j)
      (i := i) (j := j) rfl rfl h
    exact Objects.Value.object.inj (T.val.inj (congrArg Subtype.val e))
  · rintro rfl
    rfl

theorem Binder.self (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx) (i : Nat) :
    let goal := Binder.instanceGoal st cx (Binder.address i) (Binder.packL (Binder.address i))
    Typed.Derives cfg goal ∧ Execution.Derives cfg goal :=
  ⟨Binder.instance_true cfg st cx _,
   Execution.Derives.red_spec_function_has_instance_3_eq st cx (Binder.address i)
     (Binder.address i) rfl⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Binder.enabled
#print axioms JsProof.JSCert.Source.Binder.orders
#print axioms JsProof.JSCert.Source.Binder.active
#print axioms JsProof.JSCert.Source.Binder.execute
#print axioms JsProof.JSCert.Source.Binder.missing_field
#print axioms JsProof.JSCert.Source.Binder.address_guard
#print axioms JsProof.JSCert.Source.Binder.self
