import FlowClassicForInEvalBinding
import FlowSeries

/-!
Commit the caller value in the initializer. One successful head exits
through an empty break. Every following eval receives the caller value
produced by the previous initializer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForInEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ClassicForInEval (Query Outcome entries contains number index)
open ForOf (Exit Scalar Fault)
open Objects.Assign (indexKey)
variable {h : Objects.Heap Unit} {v u : Scalar} {strict : Bool} {q : Query}
  {r : ClassicForInEval.Outcome} {qs : List Query}


def loop (r : ClassicForInEval.Outcome) : Actions Scalar where
  init := .write r.caller (.done (.ok ()))
  copy := .done (.ok ())
  test := .done (.ok (number 1))
  body := .done (.stop none none)
  increment := .done (.ok ())

theorem models (r) : Models (loop r) (ClassicForInEval.loop r) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def command (h : Objects.Heap Unit) (strict : Bool) (q : Query) : Code Scalar Unit :=
  (evaluate h strict q).bind fun r =>
    (finishAt (loop r) [] 1).bind fun out =>
      match out.2.finish with
      | .normal (some .undef) => .done ()
      | _ => .blocked "expected an undefined break completion"

theorem crossed : Trace (command h strict q) v () u ↔
    ∃ r, ClassicForInEval.Crossed h strict v q r ∧ r.caller = u := by
  rw [command,bind_iff]
  constructor
  · rintro ⟨r,w,inner,client⟩
    obtain ⟨ok,rfl⟩ := eval_iff.mp inner
    obtain ⟨last,ran,endRun⟩ := ClassicForComposition.continue_iff.mp client
    have actual := (execution_iff (models _)).mp ran
    obtain ⟨start,post⟩ := ClassicForInEval.breaks r v
    obtain ⟨_,rfl⟩ := start.deterministic actual
    have same : Trace (.done ()) r.caller () u := endRun
    exact ⟨r,⟨ok,start,post⟩,(done_iff.mp same).2⟩
  · rintro ⟨r,ok,rfl⟩
    refine ⟨r,v,eval_iff.mpr ⟨ok.inner,rfl⟩,ClassicForComposition.continue_iff.mpr
      ⟨_,(execution_iff (models _)).mpr ok.ran,?_⟩⟩
    exact done_iff.mpr ⟨rfl,rfl⟩

def visits (h : Objects.Heap Unit) (strict : Bool) := Flow.Series.compile (command h strict)

theorem visits_iff :
    Trace (visits h strict qs) v () u ↔ ClassicForInEval.Sequence h strict v qs u := by
  induction qs generalizing v with
  | nil =>
    rw [visits,Flow.Series.compile,done_iff,and_iff_right rfl]
    exact ⟨fun eq => by cases eq;exact .nil,fun tr => by cases tr;rfl⟩
  | cons q qs ih =>
    change Trace ((command h strict q).bind fun _ => visits h strict qs) v () u ↔ _
    rw [AnnexEvalComposition.then_iff]
    constructor
    · rintro ⟨w,one,more⟩
      obtain ⟨r,step,rfl⟩ := crossed.mp one
      exact .cons step (ih.mp more)
    · intro seq
      cases seq with
      | cons first rest => exact ⟨_,crossed.mpr ⟨_,first,rfl⟩,ih.mpr rest⟩

theorem append {xs ys : List Query} :
    Trace (visits h strict (xs ++ ys)) v () u ↔
      ∃ w, Trace (visits h strict xs) v () w ∧ Trace (visits h strict ys) w () u :=
  Flow.Series.trace_append

theorem unchanged (tr : Trace (visits h true qs) v () u) : v = u := (visits_iff.mp tr).strict

theorem independent {other : Objects.Heap Unit} (same : other.node 0 = h.node 0)
    (tr : Trace (visits h strict qs) v () u) : Trace (visits other strict qs) v () u :=
  visits_iff.mpr ((visits_iff.mp tr).independent same)

end JsProof.Test262.ClassicForInEvalComposition
