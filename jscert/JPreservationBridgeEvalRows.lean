import JPreservationBridgeEval

namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
open Concrete Total Total.Heap Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Assertion Observation Scalar)
open Local (evalStart evalCaller evalAddress eval_state eval_context_ok eval_alloc configure)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {file : Prog} {strict : Bool} {a : Assertion} {obs : Observation}
  {o executed : Out} {f g : Fragment} {tests : List Assertion} {events : List Observation}

theorem replay {raw items : List T} {t s : T} {old : Option Scalar}
    {ts : Completions.Tokens} (scan : Completions.nested a.text = some ts)
    (image : Series.Alignment strict raw items) (source : file.val = Series.top strict raw)
    (recorded : o.val = normalOut s (slot old))
    (work : Series.Plan (configure cfg (units a.text) strict items)
      (evalStart strict) (evalCaller strict) items t (result "normal" (slot old))) :
    ∃ exec, Replay cfg strict a file o exec := by
  let src : E .t_string := ⟨units a.text,.utf16 a.text (valid_text scan)⟩
  have bound : file = image.script :=
    Subtype.ext (source.trans (image.entries.spelling strict).symm)
  have ready : Series.Ready file strict items := bound.symm ▸ image.ready
  have exit := scalar_exit (old := old) work.asBlock.effect.final work.asBlock.effect.result
  obtain ⟨actual,receipt⟩ := Local.configured cfg ready (src := src)
    (Global.text_clean _) work exit
  have seen : observe (o.val.atN 1) = scalar (old.getD .undef) := by
    rw [recorded]
    cases old <;> rfl
  refine ⟨actual,src,items,t,result "normal" (slot old),rfl,⟨_,seen⟩,?_⟩
  rw [seen]
  exact receipt

def Lift (f : Fragment) (cfg : Input) (strict : Bool) : Prop :=
  ∀ {a obs file o}, f.relates cfg strict a obs file o → ∃ exec, Replay cfg strict a file o exec

theorem Lift.merge (left : Lift f cfg strict) (right : Lift g cfg strict) :
    Lift (f.merge g) cfg strict := by
  rintro a obs file o (before | ⟨_,after⟩)
  · exact left before
  · exact right after

/-- Index preservation includes disagreements. A false entry also
requires an actual, unique eval output distinct from the expectation. -/
def Each (f : Fragment) (cfg : Input) (strict : Bool)
    (tests : List Assertion) (events : List Observation) : Prop :=
  ∀ (i : Nat) (a : Assertion) (b : Bool), tests[i]? = some a → f.classify strict a = some b →
    ∃ obs file o exec, events[i]? = some obs ∧ f.relates cfg strict a obs file o ∧
      Replay cfg strict a file o exec ∧ ((exec.val.atN 1).atN 1 = scalar a.expected ↔ b = true)

theorem Lift.each (h : Lift f cfg strict) (previous : f.Each cfg strict tests events) :
    Each f cfg strict tests events := by
  intro i a b member chosen
  obtain ⟨obs,file,o,row,rel,agreement⟩ := previous i a b member chosen
  obtain ⟨evalOut,run⟩ := h rel
  exact ⟨obs,file,o,evalOut,row,rel,run,by rw [run.observed,agreement]⟩

theorem Each.covered (h : Each f cfg strict tests events) (full : f.covered strict tests = true)
    (i : Nat) (member : tests[i]? = some a) :
    ∃ b obs file o exec, f.classify strict a = some b ∧ events[i]? = some obs ∧
      f.relates cfg strict a obs file o ∧ Replay cfg strict a file o exec ∧
      ((exec.val.atN 1).atN 1 = scalar a.expected ↔ b = true) := by
  have selected : (f.classify strict a).isSome = true :=
    List.all_eq_true.mp full a (List.mem_of_getElem? member)
  cases hit : f.classify strict a with
  | none => rw [hit] at selected; cases selected
  | some b =>
    obtain ⟨obs,file,o,exec,atObs,rel,run,eq⟩ := h i a b member hit
    exact ⟨b,obs,file,o,exec,rfl,atObs,rel,run,eq⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
