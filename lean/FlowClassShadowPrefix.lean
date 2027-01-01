import FlowClassShadowScope

/-! Extract the exact successful prefix up to the first TypeError. Any suffix
    can replace the unexecuted code once its declarations are reserved. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShadow.ShadowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.RequestFree (embed)
open DescriptorScripts (V Store State Scalar Action)

def accept (strict : Bool) (c : Command) : Code Unit :=
  (perform strict c).bind fun
    | .normal _ => .read fun t => insist (!t.extra.invalid) (.done ())
    | _ => .blocked "unexpected exception"

theorem accept_effect (strict c h) :
    effect (accept strict c) h = (step strict h (.perform c)).map receipt := by
  rw [accept,step]
  apply Flow.Linear.Gate.value (perform_effect strict c h)
  intro status t
  cases status with
  | normal =>
    rw [effect]
    apply allow
    intros
    rfl
  | _ => rfl

theorem accepted {strict c h t} :
    Runs machine (accept strict c) h () t ↔
      ∃ v, Does strict h c (.normal v,t) ∧ t.extra.invalid = false := by
  rw [Flow.Linear.Commands.exact_run (accept_effect ..),step_iff]
  constructor
  · intro ran
    cases ran with | perform ok clean => exact ⟨_,ok,clean⟩
  · exact fun ⟨_,ok,clean⟩ => .perform ok clean

def Prefix (strict : Bool) (h : Store) (cs : List Command) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (accept strict) cs) h) (Flow.VM.start (.done ()) t)

theorem fails {strict h t xs u bad rest}
    (earlier : Prefix strict h xs u)
    (stop : Runs machine (perform strict bad) u .typeError t)
    (valid : t.extra.invalid = false) :
    Runs machine (catchType strict (xs ++ bad :: rest)) h () t := by
  rw [caught]
  rw [Prefix,Flow.VM.execution_iff] at earlier
  induction xs generalizing h with
  | nil =>
    cases Flow.Series.empty.mp earlier
    exact .stop (performs.mp stop) valid
  | cons a xs ih =>
    obtain ⟨s,head,tail⟩ := Flow.Series.cons.mp earlier
    obtain ⟨v,one,clean⟩ := accepted.mp head
    exact .next one clean (ih tail)

theorem partition {strict cs h t} (ran : Runs machine (catchType strict cs) h () t) :
    ∃ xs u bad rest, cs = xs ++ bad :: rest ∧ Prefix strict h xs u ∧
      Runs machine (perform strict bad) u .typeError t ∧ t.extra.invalid = false ∧
      ∀ tail, Runs machine (catchType strict (xs ++ bad :: tail)) h () t := by
  have cut : ∃ xs u bad rest, cs = xs ++ bad :: rest ∧ Prefix strict h xs u ∧
      Runs machine (perform strict bad) u .typeError t ∧ t.extra.invalid = false := by
    rw [caught] at ran
    induction ran with
    | stop step clean => exact ⟨[],_,_,_,rfl,Flow.VM.execution_iff.mpr .done,performs.mpr step,clean⟩
    | next step clean _ ih =>
      obtain ⟨xs,u,bad,rest,rfl,earlier,stop,ok⟩ := ih
      exact ⟨_::xs,u,bad,rest,rfl,Flow.VM.execution_iff.mpr
        (Flow.Series.cons.mpr ⟨_,accepted.mpr ⟨_,step,clean⟩,Flow.VM.execution_iff.mp earlier⟩),
        stop,ok⟩
  obtain ⟨xs,u,bad,rest,split,earlier,stop,ok⟩ := cut
  exact ⟨xs,u,bad,rest,split,earlier,stop,ok,fun _ => fails earlier stop ok⟩

theorem retained {strict cs h t} (ran : Runs machine (invoke strict cs) h () t) :
    t.extra.locals = h.extra.locals ∧ ∃ u, t.nodes = u.nodes ∧
      Runs machine (catchType strict cs) (enter h cs) () u := by
  obtain ⟨u,stop,rfl⟩ := invoked.mp ran
  exact ⟨rfl,u,rfl,caught.mpr stop⟩

end JsProof.Test262.ArrayShadow.ShadowFlow
