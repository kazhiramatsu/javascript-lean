import Test262UriHooksConversion

/-!
The URI algorithm is reached only on normal conversion. A thrown text is matched by value, a built-in TypeError by its same-realm constructor prototype. Each trial starts by assigning a fresh closed object with no retained links to earlier inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHooks
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open ArrayPrimitive (Call Memory EventLog objectId Answer valueFn stringFn record)
open GeneratorMeta (V)

inductive Claim where
  | normal (expected : Text)
  | thrown (message : Text)
  | denied
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trial where
  methods : Methods
  kind : Native
  claim : Claim
  deriving Repr, DecidableEq, Lean.ToExpr

def answer (k : Native) : Claim → Objects.Completion Text → Bool
  | .normal t,.normal s => UriLiteral.checked k s (.normal t)
  | .thrown msg,.throwValue v => decide (v = .primitive (.text msg))
  | .denied,.typeError => true
  | _,_ => false

def Holds (k : Native) : Claim → Objects.Completion Text → Prop
  | .normal t,.normal s => UriLiteral.Call k s (.normal t)
  | .thrown msg,.throwValue v => v = .primitive (.text msg)
  | .denied,.typeError => BoxedBrand.TypeErrorWitness
  | _,_ => False

theorem answer_iff : answer k e c = true ↔ Holds k e c := by
  cases e <;> cases c <;>
    simp only [answer,Holds,UriLiteral.checked_iff,decide_eq_true_eq,Bool.false_eq_true,true_iff]
  exact BoxedBrand.type_error_instance

def attempt (m : Methods) := Strings.toText (operations m) (initial m) (.object objectId)

theorem attempt_iff : attempt m = some out ↔ Converts m out := Strings.coerce_iff

theorem Converts.unique (a : Converts m out) (b : Converts m other) : out = other :=
  Option.some.inj ((attempt_iff.mpr a).symm.trans (attempt_iff.mpr b))

def accepts (q : Trial) :=
  match attempt q.methods with
  | none => false
  | some (c,_) => answer q.kind q.claim c

def Finished (q : Trial) :=
  UriBinding.Signature q.kind ∧
  ∃ (c : Objects.Completion Text) (h : Memory), Converts q.methods (c,h) ∧
    h.extra = order q.methods ∧ h.nodes.length = (initial q.methods).nodes.length + allocated q.methods ∧
    Holds q.kind q.claim c

theorem accepts_iff : accepts q = true ↔ Finished q := by
  rw [accepts]
  constructor
  · intro ok
    cases result : attempt q.methods with
    | none => rw [result] at ok;cases ok
    | some out =>
      obtain ⟨c,h⟩ := out
      rw [result] at ok
      have hit := attempt_iff.mp result
      exact ⟨UriBinding.signature _,c,h,hit,hit.effects.1,hit.effects.2,answer_iff.mp ok⟩
  · rintro ⟨_,c,h,run,_,_,got⟩
    rw [attempt_iff.mpr run]
    exact answer_iff.mpr got

theorem Finished.threw (ok : Finished q) (e : q.claim = .thrown msg) :
    ∃ h, attempt q.methods = some (.throwValue (.primitive (.text msg)),h) ∧ h.extra = order q.methods := by
  obtain ⟨_,c,h,run,trace,_,effect⟩ := ok
  rw [e] at effect
  cases c with
  | normal | typeError => cases effect
  | throwValue v =>
    cases effect
    exact ⟨h,attempt_iff.mpr run,trace⟩

theorem Finished.denied (ok : Finished q) (e : q.claim = .denied) :
    ∃ h, attempt q.methods = some (.typeError,h) ∧ h.extra = order q.methods ∧ BoxedBrand.TypeErrorWitness := by
  obtain ⟨_,c,h,run,trace,_,effect⟩ := ok
  rw [e] at effect
  cases c with
  | normal | throwValue => cases effect
  | typeError => exact ⟨h,attempt_iff.mpr run,trace,effect⟩

structure Program where
  trials : List Trial
  deriving Repr,Lean.ToExpr

def approved (a : Program) := !a.trials.isEmpty && a.trials.all accepts

def Effects (a : Program) :=
  a.trials.isEmpty = false ∧ ∀ q ∈ a.trials, Finished q

theorem approved_iff : approved a = true ↔ Effects a := by
  rw [approved,Effects,Bool.and_eq_true,Bool.not_eq_true',checked_all]
  exact and_congr Iff.rfl ⟨fun ok q h => accepts_iff.mp (ok q h),
    fun ok q h => accepts_iff.mpr (ok q h)⟩

end JsProof.Test262.UriHooks
