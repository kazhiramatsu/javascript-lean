import JFlowBranches

/-!
An early exit skips the continuation even when it occurs inside
a new lexical block. The branch condition selects the continuation
before any of its call permissions are used.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Control
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Condition Branches Blocks
variable {m : Module} {keys : List String} {a b : Stmt} {ss tail : List Stmt}
  {e : Flow.Expr} {s t u : World} {sys : Machine} {f : InputsByName}

theorem layered {A B C : Type} {first : Action A} {middle : A → Action B}
    {last : B → Action C} {x : A} {out : Flow.Exit C}
    (prefixRun : Runs sys first s (.ok x) u) :
    Runs sys (Act.bind (Act.bind first middle) last) s out t ↔
    Runs sys (Act.bind (middle x) last) u out t := by
  unfold Act.bind
  rw [Runs.bind_iff,Runs.bind_iff]
  apply exists_congr
  intro r
  apply exists_congr
  intro v
  exact and_congr_left fun _ => Application.next_iff prefixRun

def skip (p : Blocks.Program m keys ss) : Blocks.Program m keys (.skip :: ss) where
  compute := p.compute
  needs := p.needs
  covered := p.covered
  runs := by
    intro cs s input gate frame
    obtain ⟨t,ran,same⟩ := p.runs gate frame
    refine ⟨t,Runs.sequence ?_ ran,same⟩
    rw [exec]
    exact .done
  required := by
    intro cs s input out t frame run
    rw [execList] at run
    have idle : Runs (guarded m cs) (exec m .skip) s (.ok ()) s := by rw [exec]; exact .done
    exact p.required frame ((Application.next_iff idle).mp run)

theorem push (frame : Local m s keys f) : Local m {s with frames := [] :: s.frames} keys f :=
  ⟨⟨_,_,rfl⟩,frame.read,frame.parent⟩

def block (code : Blocks.Program m keys ss) (tail : List Stmt) :
    Blocks.Program m keys (.block ss :: tail) where
  compute := code.compute
  needs := code.needs
  covered := code.covered
  runs := by
    intro cs s input gate frame
    obtain ⟨t,inside,same,depth⟩ := code.runs (s := {s with frames := [] :: s.frames})
      gate (push frame)
    cases eq : t.frames with
    | nil =>
      rw [eq] at depth
      cases depth
    | cons localFrame outer =>
      refine ⟨{t with frames := outer},Runs.abrupt ?_,same,?_⟩
      · rw [exec,Act.scope]
        apply Runs.read
        apply Runs.write
        apply inside.bind
        apply Runs.read
        rw [eq]
        exact .write .done
      · rw [eq] at depth
        exact Nat.succ.inj depth
  required := by
    intro cs s input out t frame run
    rw [execList,exec] at run
    obtain ⟨v,u,first⟩ := Application.prefix_run run
    have wpScope : wp (guarded m cs) (Act.scope [] (execList m ss)) (fun _ _ => True) s :=
      ⟨v,u,first,trivial⟩
    obtain ⟨_,_,ran,_⟩ := wp.scope.mp wpScope
    exact code.required (s := {s with frames := [] :: s.frames}) (push frame) ran

def branch (test : Test m keys e) (yes : Blocks.Program m keys (a::tail))
    (no : Blocks.Program m keys (b::tail)) :
    Blocks.Program m keys (.branch e a b :: tail) where
  compute f := pick (test.compute f) (yes.compute f) (no.compute f)
  needs cs h f := test.needs cs h f ∧ after (test.compute f)
    (fun v => if Flow.truth v then yes.needs cs h f else no.needs cs h f)
  covered := by
    intro cs gate h f
    refine ⟨test.covered gate _ _,after_iff.mpr ?_⟩
    intro v _
    split
    · exact yes.covered gate _ _
    · exact no.covered gate _ _
  runs := by
    intro cs s f gate frame
    have head := test.runs gate.1 frame
    cases hit : test.compute f with
    | error err =>
      rw [hit] at head
      refine ⟨s,Runs.abrupt ?_,rfl,rfl⟩
      rw [exec]
      exact Application.stop head
    | ok v =>
      rw [hit] at head
      have need := after_iff.mp gate.2 v hit
      cases value : Flow.truth v <;> rw [value] at need
      · obtain ⟨t,ran,same⟩ := no.runs need frame
        refine ⟨t,?_,same⟩
        rw [execList,exec,layered head,value,pick,value]
        rw [execList] at ran
        exact ran
      · obtain ⟨t,ran,same⟩ := yes.runs need frame
        refine ⟨t,?_,same⟩
        rw [execList,exec,layered head,value,pick,value]
        rw [execList] at ran
        exact ran
  required := by
    intro cs s f out t frame run
    rw [execList,exec] at run
    obtain ⟨_,_,select⟩ := Application.prefix_run run
    obtain ⟨_,_,prefixRun⟩ := Application.prefix_run select
    have legal := test.required frame prefixRun
    refine ⟨legal,after_iff.mpr ?_⟩
    intro v hit
    have head := test.runs legal frame
    rw [hit] at head
    rw [layered head] at run
    cases eq : Flow.truth v <;> rw [eq] at run
    · exact no.required frame (out := out) (t := t) (by rw [execList]; exact run)
    · exact yes.required frame (out := out) (t := t) (by rw [execList]; exact run)

end JsProof.JSCert.FlowBridge.Control
