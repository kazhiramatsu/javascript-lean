import JModelScriptBreakClose
import JModelPipeline

/-!
Bounded exact addition and the checked abrupt and normal completions
are tied to the two properties and the expectation read from source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ScriptBreakFile
open Test262 Test262.LabelBreak ScriptBreakWalk ScriptBreakClose
open GeneratorMeta (num)
open AnnexEvalComposition (Trace)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : LabelBreak.Program}

def Evidence (p : LabelBreak.Program) :=
  p.offset + p.left ≤ 2^53 ∧ p.expected ≤ 2^53 ∧
    Trace (scriptPlan p) (before p) (.normal (some .undef)) (after p)

theorem observed_iff : Evidence p ↔ LabelBreak.Observed p := by
  constructor
  · rintro ⟨bound,expected,trace⟩
    have ok := (run_iff bound).mp trace
    exact ⟨bound,expected,read_left p,(exactly_one bound).1,(exactly_one bound).2,
      (script_iff bound).mp ok,ok⟩
  · rintro ⟨bound,expected,_,_,_,_,run⟩
    exact ⟨bound,expected,(run_iff bound).mpr run⟩

theorem value_kept (ok : Evidence p) :
    Trace (visit p) (before p)
      ([key₁],.stop (some "lbl") (some (num (p.offset+p.left)))) (after p) ∧
    Trace (closed p) (before p) (.normal (some (num (p.offset+p.left)))) (after p) ∧
    (Values.Number.ofNat (p.offset + p.left)).finiteUnits =
      some (false,p.offset * 2^1074 + p.left * 2^1074) ∧
    passes p (after p) = true :=
  ⟨(first_only ok.1).mpr ⟨rfl,rfl,rfl⟩,(closed_iff ok.1).mpr ⟨rfl,rfl⟩,
    (add_units ok.1).2.2,(script_iff ok.1).mp ((run_iff ok.1).mp ok.2.2)⟩

theorem file : LabelBreak.Pass strict src ↔
    Accepted sys s LabelBreak.lex LabelBreak.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,h,k,done⟩ => ⟨ts,b,h,k,observed_iff.mpr done⟩,
    fun ⟨ts,b,h,k,done⟩ => ⟨ts,b,h,k,observed_iff.mp done⟩⟩

end JsProof.JSCert.Registered.ScriptBreakFile
