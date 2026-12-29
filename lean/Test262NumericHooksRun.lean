import Test262NumericHooksOrder

/-!
The normal path inside a protected check must really succeed. It is
insufficient that an unrelated error could be swallowed by its catch.
Abrupt paths check either the exact thrown string or the TypeError brand.
Each trial overwrites the prior binding with a fresh literal and has
closed callbacks, as in the shared ArrayPrimitive projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericHooks
open JsProof.Values JsProof.Objects
open ArrayPrimitive (Body Methods Call Memory EventLog objectId initial conversion)
open NumericPrefix (V Invoked)

inductive Claim where
  | same (n : Number)
  | strict (n : Number)
  | pair (radix : Number)
  | thrown (message : Text)
  | denied
  deriving Repr,Lean.ToExpr

structure Trial where
  methods : Methods
  useAs : Use
  claim : Claim
  deriving Repr,Lean.ToExpr

def comparison (n : Number) : NumericPrefix.Call :=
  ⟨.integer,.text [49,49],some (.number n)⟩

def answer : Claim → Objects.Completion Number → Bool
  | .same n,.normal x => x.sameValue n
  | .strict n,.normal x => x.strictEqual n
  | .pair n,.normal x => decide ((comparison n).eval NumericPrefix.reject = some x)
  | .thrown msg,.throwValue value => decide (value = .primitive (.text msg))
  | .denied,.typeError => true
  | _,_ => false

def Holds : Claim → Objects.Completion Number → Prop
  | .same n,.normal x => x = n
  | .strict n,.normal x => x.strictEqual n = true
  | .pair n,.normal x => ∀ p, (comparison n).Effect p x
  | .thrown msg,.throwValue value => value = .primitive (.text msg)
  | .denied,.typeError => BoxedBrand.TypeErrorWitness
  | _,_ => False

theorem answer_iff : answer e c = true ↔ Holds e c := by
  cases e <;> cases c <;> simp only [answer,Holds,Number.sameValue,decide_eq_true_eq,
    Bool.false_eq_true,true_iff]
  · rw [NumericPrefix.Call.eval_iff]
    exact ⟨fun ok p => Invoked.every ok p,fun all => all NumericPrefix.reject⟩
  · exact BoxedBrand.type_error_instance

def attempt (q : Trial) :=
  NumericPrefix.run (operations q.methods) NumericPrefix.reject q.useAs.op (initial q.methods)
    q.useAs.input q.useAs.base

def accepts (q : Trial) :=
  match attempt q with
  | none => false
  | some (c,_) => answer q.claim c

def Finished (q : Trial) : Prop :=
  ∃ c h, (∀ p, Entered q.methods q.useAs p (c,h)) ∧
    h.extra = order q.methods q.useAs.hint ∧ Holds q.claim c

theorem accepts_iff : accepts q = true ↔ Finished q := by
  rw [accepts]
  constructor
  · intro yes
    cases step : attempt q with
    | none => rw [step] at yes;cases yes
    | some out =>
      obtain ⟨c,h⟩ := out
      rw [step] at yes
      have hit : Entered q.methods q.useAs NumericPrefix.reject (c,h) :=
        NumericPrefix.invoked_iff.mp step
      exact ⟨c,h,fun p => Invoked.every hit p,order_exact hit,answer_iff.mp yes⟩
  · rintro ⟨c,h,all,_,observed⟩
    have eq : attempt q = some (c,h) := NumericPrefix.invoked_iff.mpr (all NumericPrefix.reject)
    rw [eq]
    exact answer_iff.mpr observed

theorem Finished.threw (ok : Finished q) (expected : q.claim = .thrown msg) :
    ∃ h, attempt q = some (.throwValue (.primitive (.text msg)),h) ∧
      h.extra = order q.methods q.useAs.hint := by
  obtain ⟨c,h,all,trace,effect⟩ := ok
  rw [expected] at effect
  cases c with
  | normal | typeError => cases effect
  | throwValue v =>
    cases effect
    exact ⟨h,NumericPrefix.invoked_iff.mpr (all NumericPrefix.reject),trace⟩

theorem Finished.typeError (ok : Finished q) (expected : q.claim = .denied) :
    ∃ h, attempt q = some (.typeError,h) ∧
      h.extra = order q.methods q.useAs.hint ∧ BoxedBrand.TypeErrorWitness := by
  obtain ⟨c,h,all,trace,effect⟩ := ok
  rw [expected] at effect
  cases c with
  | normal | throwValue => cases effect
  | typeError => exact ⟨h,NumericPrefix.invoked_iff.mpr (all NumericPrefix.reject),trace,effect⟩

structure Program where
  trials : List Trial
  deriving Repr,Lean.ToExpr

def approved (a : Program) :=
  !a.trials.isEmpty && a.trials.all accepts

def Effects (a : Program) :=
  a.trials.isEmpty = false ∧ ∀ q ∈ a.trials, Finished q

theorem approved_iff : approved a = true ↔ Effects a := by
  rw [approved,Effects,Bool.and_eq_true,Bool.not_eq_true',checked_all]
  exact and_congr Iff.rfl ⟨fun ok q m => accepts_iff.mp (ok q m),
    fun ok q m => accepts_iff.mpr (ok q m)⟩

end JsProof.Test262.NumericHooks
