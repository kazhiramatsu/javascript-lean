import Test262AnnexResolutionSyntax

/-!
Main criterion for the non-strict lookup and simple-catch experiments. The declaration sequence uses the proved trace on precisely eight rescanned arguments. The global read path instead tests the observed value, including the effect of the handler had the global not existed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexResolution
open AnnexEval (V State Form)
open GeneratorMeta (key str repack unpack)

def check : Program → Bool
  | .readback form expected => (attempt form).any (Properties.same expected.value)
  | .caught ds => decide (ds = calls)

inductive Observed : Program → Prop
  | readback : instantiate form = some (installed form) →
      TryFlow.Execution .undef readF (some remember) none
        (installed form) (.normal (some fresh),installed form) →
      (installed form).globals.own (key "err") = some errDesc →
      attempt form = some expected.value → Observed (.readback form expected)
  | caught : ds = calls →
      TryFlow.Execution .undef (TryFlow.raise thrown) (some (handling ds)) none
        caller (.normal (some .undef),afterStream) →
      Trace ds ⟨thrown,caller⟩ ⟨thrown,afterStream⟩ →
      afterStream.globals.own (key "err") = some (.fresh (.object finalId)) →
      Observed (.caught ds)

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | readback form n =>
    obtain ⟨executed,read⟩ := resolved form
    rw [check,read]
    change Properties.same n.value .undef = true ↔ _
    rw [Properties.same_iff]
    constructor
    · intro eq
      obtain ⟨ran,_,err,_⟩ := installed_script form
      exact .readback ran executed err (by rw [eq,read])
    · intro obs
      cases obs with
      | readback _ _ _ ok => exact Option.some.inj (ok.symm.trans read)
  | caught ds =>
    rw [check,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact .caught rfl (caught_calls _) (trace _) final_binding.1
    · intro obs
      cases obs with
      | caught eq _ _ _ => exact eq

theorem Observed.caught_sources {ts ds} (link : Linked ts (.caught ds))
    (accepted : Observed (.caught ds)) :
    ∃ args, source ts = some (.caught args) ∧ args.length = 8 ∧ Bodies args calls ∧
      Trace calls ⟨thrown,caller⟩ ⟨thrown,afterStream⟩ := by
  cases link with
  | caught src bodies =>
    cases accepted with
    | caught same _ sequence _ =>
      cases same
      exact ⟨_,src,bodies.length,bodies,sequence⟩

end JsProof.Test262.AnnexResolution
