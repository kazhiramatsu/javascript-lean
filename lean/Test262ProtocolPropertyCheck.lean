import Test262ProtocolSymbol

/-! The descriptor check uses only the intrinsic site and supplied
assertions. The active helper probe reads, attempts a write, restores
and deletes the actual symbol property or function metadata key. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ProtocolProperty
open Objects
open ProtocolSymbols
open JsProof.Test262.Properties (Field Site Probed)
open PrimitiveHome (key)

structure Program where
  method : Method
  field : Field
  value : Option Values.Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def Program.site (p : Program) := p.method.site p.field

def target : Field → ObjectId
  | .method => 1
  | _ => 2

def property (m : Method) : Field → Key
  | .method => m.property
  | .name => key "name"
  | .length => key "length"

def checks (site : Site) : Option Values.Datum → Bool
  | none => true
  | some d => JsProof.Test262.Properties.same (.primitive d) (site.original 2)

def check (p : Program) := checks p.site p.value &&
  decide (p.writable = p.site.writable ∧ p.enumerable = false ∧ p.configurable = true)

def Conditions (p : Program) :=
  (∀ d, p.value = some d → Objects.Value.primitive d = p.site.original 2) ∧
  p.writable = p.site.writable ∧ p.enumerable = false ∧ p.configurable = true

theorem check_iff : check p = true ↔ Conditions p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,Conditions]
  apply and_congr_left'
  cases eq : p.value with
  | none => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | some d =>
    rw [checks,JsProof.Test262.Properties.same_iff]
    exact ⟨fun ok _ h => (by cases h;exact ok),fun proof => proof d rfl⟩

def Verified (p : Program) :=
  Conditions p ∧ resolve p.method.root p.method.constant.name = some p.method ∧
    ∀ call : Calls Unit, Lookup p.method (initial p.method) call ∧
      ∃ after, Probed call (initial p.method) (target p.field) (property p.method p.field)
        (p.site.original 2) p.site.trial p.site.writable after

theorem present (m : Method) (f : Field) :
    ∃ o, (initial m).node (target f) = some o ∧
      o.own (property m f) = some ((m.site f).descriptor 2) := by
  cases f with
  | name | length => exact ⟨_,rfl,rfl⟩
  | method =>
    cases m with
    | iterator => exact ⟨_,rfl,rfl⟩
    | regexp h => cases h <;> exact ⟨_,rfl,rfl⟩

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨binding,safe,_⟩ := listed p.method
  refine ⟨check_iff.mp ok,binding,fun call => ⟨ProtocolSymbols.lookup _ call,?_⟩⟩
  obtain ⟨o,node,own⟩ := present p.method p.field
  exact JsProof.Test262.Properties.probed call node own (p.site.distinct 2 safe)

end JsProof.Test262.ProtocolProperty
