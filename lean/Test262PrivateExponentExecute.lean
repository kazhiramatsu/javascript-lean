import Test262PrivateExponentState

/-!
ES2025 §6.1.6.1.3 distinguishes deterministic evaluation from a particular approximation. Use the existing conditional rule for the exact target and prove a separate execution result for every approximation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrivateExponent
open Values (Datum Number)
open Objects
open Objects.Compound.Power (Engine number ExactAt Inputs withEngine)
open Classes (Address)
open CompoundPrivate (HeapState)
open GeneratorMeta (unpack repack guarded)

def operand (e : Engine) := e (.ofNat 10) (.ofNat 3)

def steps (p : Program) := p.expand.actions (address p) .undef

def Executes (p : Program) (e : Engine) (out : Outcome Classes.Memory Objects.Value) :=
  Objects.Compound.Executes (withEngine (steps p) e) p.expand.op (heap p) out

theorem old (p : Program) :
    (steps p).read (heap p) (address p) = some (.normal (address p,number 10),heap p) := by
  change CompoundPrivate.get _ _ = _
  rw [CompoundPrivate.get,read]
  rfl

/-- The output of Number::exponentiate supplies the result and the value
written to the public method's private reference, for any selected policy. -/
theorem executes (p : Program) (e : Engine) :
    Executes p e (.normal (.primitive (.number (operand e))),after p (operand e)) := by
  apply Objects.Compound.run_iff.mp
  cases p <;> rfl

theorem representable : Inputs 10 3 := by
  exact ⟨rfl,rfl,rfl⟩

theorem exact_result (p : Program) (e : Engine) :
    Executes p e (.normal (number 1000),after p (.ofNat 1000)) ↔ ExactAt e 10 3 := by
  have equivalence := Objects.Compound.Power.exact_iff
    (a := steps p) (x := 10) (n := 3) (left := address p) (h := heap p) (t := heap p)
    (ref := address p) (u := heap p) (v := heap p) (w := after p (.ofNat 1000))
    e rfl (old p) rfl
  exact ⟨fun run => (equivalence.mp ⟨representable,run⟩).2.1,
    fun exactAt => (equivalence.mpr ⟨representable,exactAt,written p (.ofNat 1000)⟩).2⟩

def Accepted (p : Program) (e : Engine) : Prop :=
  ∃ out t, p.expand.Installed (address p) (heap p) ∧ Executes p e out ∧
    p.expand.verify (address p) out = some t

theorem accepted_iff (p : Program) (e : Engine) : Accepted p e ↔ ExactAt e 10 3 := by
  constructor
  · rintro ⟨out,t,_,evaluated,ok⟩
    have observed := CompoundPrivate.observed_field
      (d := num 1000) (expected := num 1000) (p := p.expand) rfl ok
    obtain ⟨h,eq,_⟩ := observed
    have result := (Objects.Compound.Executes.unique evaluated (executes p e)).symm.trans eq
    exact Datum.number.inj (Objects.Value.primitive.inj
      (Objects.Completion.normal.inj (congrArg Prod.fst result)))
  · intro exactAt
    refine ⟨_,after p (.ofNat 1000),installed p,(exact_result p e).mpr exactAt,?_⟩
    cases p <;> rfl

end JsProof.Test262.PrivateExponent
