import Test262ThrowerIntrinsicOrder

set_option backward.match.sparseCases false
namespace JsProof.Test262.ThrowerIntrinsic
open Objects
open DescriptorScripts (Modes V)
open PrototypeGuards (Fields Metadata)
open PrototypeGlobals (thrower parent boolean typeOf)
open ThrowType (Side)

inductive Observation where
  | extensible | frozen | typeofValue | prototype
  | own (r : BoundProperties.Restricted)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | scalar (d : Values.Datum)
  | parent
  deriving Repr, Lean.ToExpr

def Expected.value : Expected → V
  | .scalar d => .primitive d
  | .parent => .object PrototypeGlobals.parent

def observe (i : ObjectId) : Observation → Option V
  | .extensible => do return boolean (← realm.node i).extensible
  | .frozen => do
    let (.normal result,_) ← Integrity.run Integrity.ordinary realm i (.check .frozen) | none
    return boolean result
  | .typeofValue => some (typeOf (.object i))
  | .prototype => do
    let (.normal v,_) ← Lineage.reflectGet realm (.object i) | none
    return v
  | .own k => do return boolean ((← realm.node i).own k.key).isSome

theorem arguments_absent (k : BoundProperties.Restricted) :
    observe thrower (.own k) = some (boolean false) := by cases k <;> rfl

theorem function_type :
    observe thrower .typeofValue = some (.primitive (.text (Assignments.ascii "function"))) := rfl

def agrees (m : Metadata) (f : Fields) :=
  Properties.same (.primitive f.value) m.value && !f.writable && !f.enumerable && !f.configurable

theorem agrees_iff {m : Metadata} {f : Fields} :
    agrees m f = true ↔
    Objects.Value.primitive f.value = m.value ∧ f.writable = false ∧
      f.enumerable = false ∧ f.configurable = false := by
  unfold agrees
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Properties.same_iff,
    Bool.not_eq_true',Bool.not_eq_true',Bool.not_eq_true']
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

inductive Program where
  | indices (s : Subject) (gap : Nat)
  | inspect (o : Observation) (w : Expected)
  | metadata (m : Metadata) (f : Fields)
  | invoke (typeError : Bool)
  | unmapped (simple getterSame setterSame : Bool)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .metadata .. => true
  | _ => false

def same (o : Observation) (w : Expected) :=
  match observe thrower o with
  | some v => Properties.same v w.value
  | none => false

theorem same_iff (o : Observation) (w : Expected) :
    same o w = true ↔ observe thrower o = some w.value := by
  unfold same
  cases observe thrower o with
  | none => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | some v => exact (Properties.same_iff _ _).trans ⟨congrArg some,Option.some.inj⟩

def check (_ : Modes) (helper : Bool) (p : Program) : Bool :=
  (p.helper == helper) && match p with
    | .indices s gap => ordered s gap
    | .inspect o w => same o w
    | .metadata m f => agrees m f
    | .invoke typeError => typeError
    | .unmapped _ getterOK setterOK => getterOK && setterOK

def Verified (helper : Bool) (p : Program) : Prop :=
  p.helper = helper ∧ callee true true .getter = some thrower ∧ match p with
  | .indices s gap => ∃ i j, order s = some (i,j) ∧ j = i+gap
  | .inspect o w => observe thrower o = some w.value
  | .metadata m f => Probed m ∧ Objects.Value.primitive f.value = m.value ∧
      f.writable = false ∧ f.enumerable = false ∧ f.configurable = false
  | .invoke typeError => typeError = true ∧ ∀ self, call thrower self [] = some (.typeError,realm)
  | .unmapped simple getterOK setterOK =>
    getterOK = true ∧ setterOK = true ∧
      ∀ (strict : Bool) (side : Side),
        callee (simple || strict) simple side = callee true true .getter

theorem verified {m : Modes} {helper : Bool} {p : Program}
    (accepted : check m helper p = true) : Verified helper p := by
  obtain ⟨kind,ok⟩ := Bool.and_eq_true_iff.mp accepted
  refine ⟨eq_of_beq kind,unmapped rfl _,?_⟩
  cases p with
  | indices => exact ordered_iff.mp ok
  | inspect o w => exact (same_iff o w).mp ok
  | metadata m f => exact ⟨probed m,agrees_iff.mp ok⟩
  | invoke => exact ⟨ok,fun self => called self []⟩
  | unmapped simple _ _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨a,b,fun strict side => ?_⟩
    rw [unmapped (by cases simple <;> cases strict <;> rfl),unmapped rfl]

end JsProof.Test262.ThrowerIntrinsic
