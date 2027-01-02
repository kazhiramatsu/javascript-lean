import JFlowPieces

/-!
A braced statement enters its own frame. On every completion it drops
exactly one frame. Only the normal completion feeds the projected writes
to the surrounding continuation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Lexical
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings Pieces
variable {m : Module} {s t : World} {keys : List String} {f : InputsByName} {rights : Rights}
  {ss : List Stmt} {a b : Stmt} {e : Flow.Expr} {xs : Journal.Log} {cs : Contracts}
  {sys : Machine} {name : String} {w : Bool}

theorem close {out : Flow.Exit Unit}
    (inside : Runs sys (execList m ss) (Journal.enter s) out t)
    (depth : t.frames.length = (Journal.enter s).frames.length) :
    Runs sys (exec m (.block ss)) s out (Journal.pop t) ∧
      (Journal.pop t).frames.length = s.frames.length := by
  cases eq : t.frames with
  | nil =>
    rw [eq] at depth
    cases depth
  | cons localFrame outer =>
    constructor
    · rw [exec,Act.scope]
      apply Runs.read
      apply Runs.write
      apply inside.bind
      apply Runs.read
      unfold Journal.pop
      rw [eq]
      exact .write .done
    · rw [eq] at depth
      unfold Journal.pop
      rw [eq]
      exact Nat.succ.inj depth

def block (code : Body m keys rights ss) : Piece m keys rights (.block ss) where
  compute := code.compute
  needs := code.needs
  covered := code.covered
  runs := by
    intro cs s input gate frame
    obtain ⟨t,inside,same,depth,eff⟩ := code.runs (s := Journal.enter s) gate (nested frame)
    obtain ⟨ran,len⟩ := close inside depth
    refine ⟨Journal.pop t,ran,same,len,?_⟩
    cases hit : code.compute input with
    | error => trivial
    | ok xs =>
      rw [hit] at eff
      exact ⟨eff.1,Eq.trans eff.2 Journal.empty⟩
  required := by
    intro cs s input out t frame run
    rw [exec] at run
    have wpScope : wp (guarded m cs) (Act.scope [] (execList m ss)) (fun _ _ => True) s :=
      ⟨out,t,run,trivial⟩
    obtain ⟨_,_,ran,_⟩ := wp.scope.mp wpScope
    exact code.required (s := Journal.enter s) (nested frame) ran

def initializer (name : String) (arg : Answer) (f : InputsByName) (k : InputsByName → Outcome) :
    Outcome :=
  match arg with
  | .error e => .error (.error e)
  | .ok v => (k (put name v f)).map (Journal.hide name)

def declare (w : Bool) (name : String) (rhs : Calculation m keys e)
    (tail : Body m (name :: keys) (shadow rights name w) ss) :
    Body m keys rights (.declare w name e :: ss) where
  compute f := initializer name (rhs.compute f) f tail.compute
  needs cs h f := rhs.needs cs h f ∧ after (rhs.compute f)
    (fun v => tail.needs cs h (put name v f))
  covered := by
    intro cs ok h f
    exact ⟨rhs.covered ok _ _,after_iff.mpr (fun _ _ => tail.covered ok _ _)⟩
  runs := by
    intro cs s input gate frame
    have first := rhs.runs gate.1 frame.base
    cases value : rhs.compute input with
    | error err =>
      rw [value] at first
      refine ⟨s,Runs.abrupt ?_,rfl,rfl,trivial⟩
      rw [exec]
      exact Application.stop first
    | ok v =>
      rw [value] at first
      obtain ⟨u,later,same,depth,eff⟩ := tail.runs (s := Locals.extend s w name v)
        (after_iff.mp gate.2 v value) (extended frame)
      have length : u.frames.length = s.frames.length := by
        rw [depth]
        unfold Locals.extend
        cases s.frames <;> rfl
      have introLocal : Runs (guarded m cs) (exec m (.declare w name e)) s (.ok ())
          (Locals.extend s w name v) := by
        rw [exec]
        exact first.thenDo (Locals.entered frame.base)
      rw [initializer]
      cases answer : tail.compute (put name v input) with
      | error ended =>
        rw [answer] at later
        exact ⟨u,Runs.sequence introLocal later,same,length,trivial⟩
      | ok xs =>
        rw [answer] at later eff
        exact ⟨u,Runs.sequence introLocal later,same,length,eff.1.hide,Eq.trans eff.2 Journal.projection⟩
  required := by
    intro cs s input out t frame run
    rw [execList,exec] at run
    obtain ⟨_,_,decl⟩ := Application.prefix_run run
    obtain ⟨_,_,evaled⟩ := Application.prefix_run decl
    have legal := rhs.required frame.base evaled
    refine ⟨legal,after_iff.mpr ?_⟩
    intro v val
    have first := rhs.runs legal frame.base
    rw [val] at first
    have introLocal : Runs (guarded m cs) (exec m (.declare w name e)) s (.ok ())
        (Locals.extend s w name v) := by
      rw [exec]
      exact first.thenDo (Locals.entered frame.base)
    exact tail.required (s := Locals.extend s w name v) (extended frame)
      ((Application.next_iff introLocal).mp run)

end JsProof.JSCert.FlowBridge.Lexical
