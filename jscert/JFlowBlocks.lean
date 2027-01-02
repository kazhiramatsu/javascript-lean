import JFlowBindings

/-!
Compose statement lists whose every execution returns or throws.
A local initializer runs once. Later computations see its value only
after successful initialization. Local frames may change while the
heap at every exit remains identical to the entry heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Blocks
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
variable {rights : Bindings.Rights}
variable {m : Module} {s t : World} {cs : Contracts} {keys : List String} {input : InputsByName}
  {name : String} {w : Bool} {e : Flow.Expr} {ss : List Flow.Stmt} {sys : Machine}

def signal : Answer → Abrupt
  | .ok x => .ret (big x)
  | .error err => fault err

theorem finish {result : Answer}
    (run : Runs sys (execList m ss) s (.error (signal result)) t) :
    Runs sys (body m ss) s (Exponent.result result) t := by
  apply run.bind
  cases result with
  | ok => exact .done
  | error err => cases err <;> exact .done

structure Program (m : Module) (keys : List String) (ss : List Flow.Stmt)
    (rights : Bindings.Rights := Bindings.writable) where
  compute : InputsByName → Answer
  needs : Contracts → Heap → InputsByName → Prop
  covered : ∀ {cs}, Permitted m cs → ∀ h input, needs cs h input
  runs : ∀ {cs s input}, needs cs s.heap input → Bindings.Scope m s keys input rights →
    ∃ t, Runs (guarded m cs) (execList m ss) s (.error (signal (compute input))) t ∧
      t.heap = s.heap ∧ t.frames.length = s.frames.length
  required : ∀ {cs s input out t}, Bindings.Scope m s keys input rights →
    Runs (guarded m cs) (execList m ss) s out t → needs cs s.heap input

theorem Program.body (p : Program m keys ss rights) (gate : p.needs cs s.heap input)
    (frame : Bindings.Scope m s keys input rights) :
    ∃ t, Runs (guarded m cs) (ReadFormula.body m ss) s (Exponent.result (p.compute input)) t ∧
      t.heap = s.heap := by
  obtain ⟨t,ran,same,_⟩ := p.runs gate frame
  exact ⟨t,finish ran,same⟩

theorem Program.required_body (p : Program m keys ss rights)
    {out : Reply} (frame : Bindings.Scope m s keys input rights)
    (run : Runs (guarded m cs) (ReadFormula.body m ss) s out t) : p.needs cs s.heap input := by
  obtain ⟨_,_,ran,_⟩ := Runs.bind_iff.mp run
  exact p.required frame ran

def returned (arg : Calculation m keys e) (rest : List Flow.Stmt := []) :
    Program m keys (.ret e :: rest) rights where
  compute := arg.compute
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s input gate frame
    have run := arg.runs gate frame.base
    refine ⟨s,Runs.abrupt ?_,rfl,rfl⟩
    rw [exec]
    cases val : arg.compute input with
    | ok x =>
      rw [val] at run
      exact run.thenDo .done
    | error err =>
      rw [val] at run
      exact Application.stop run
  required := by
    intro cs s input out t frame run
    rw [execList] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    rw [exec] at first
    obtain ⟨_,_,value⟩ := Application.prefix_run first
    exact arg.required frame.base value

def declare (w : Bool) (name : String) (rhs : Calculation m keys e)
    (tail : Program m (name :: keys) ss (Bindings.shadow rights name w)) : Program m keys (.declare w name e :: ss) rights where
  compute f := step (rhs.compute f) fun v => tail.compute (put name v f)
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
      refine ⟨s,Runs.abrupt ?_,rfl,rfl⟩
      rw [exec]
      exact Application.stop first
    | ok v =>
      rw [value] at first
      obtain ⟨u,later,same,depth⟩ := tail.runs (s := Locals.extend s w name v) (after_iff.mp gate.2 v value)
        (Bindings.extended (w := w) frame)
      have length : u.frames.length = s.frames.length := by
        rw [depth]
        unfold Locals.extend
        cases s.frames <;> rfl
      refine ⟨u,Runs.sequence ?_ later,same,length⟩
      rw [exec]
      exact first.thenDo (Locals.entered frame.base)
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
    exact tail.required (s := Locals.extend s w name v) (Bindings.extended frame) ((Application.next_iff introLocal).mp run)

end JsProof.JSCert.FlowBridge.Blocks
