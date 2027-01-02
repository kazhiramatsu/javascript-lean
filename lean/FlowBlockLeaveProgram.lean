import FlowBlockLeaveLoop

/-!
The helper is allocated before local declarations. The before, crossing
and after segments share the same memory. At the end the global chain
is restored and the updated cells and event log are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockLeaveComposition
open Flow.Linear
open GeneratorMeta (V num)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open BlockBindings (Cmd Exit restore)
open BlockBindingsComposition (load load_eq run run_iff)
open BlockLeave (Frame Middle Counted)
variable {s t u : Frame} {cmd : Cmd} {c : Exit} {x : String} {z : V}
  {p : BlockLeave.Program} {strict : Bool} {m : Middle} {loop : Counted} {n : Nat}

open BlockBindings (initial tests calls)
open BlockBindingsComposition (reserve reserve_eq allocate allocate_eq enter enter_eq)
variable {g : Frame}

def setup (helper : Bool) : Code Frame Unit :=
  if helper then (reserve ⟨"f",false⟩).bind fun _ => allocate else .done ()

theorem setup_iff {helper} : Trace (setup helper) (initial strict) () g ↔
    BlockLeave.setup strict helper = some g := by
  rw [Trace,store_trace,setup,BlockLeave.setup]
  cases helper with
  | false => rfl
  | true => exact congrArg (· = some g) ((store_prefix (reserve_eq ..) allocate).trans
      (allocate_eq _)) |>.to_iff

def before (p : BlockLeave.Program) : Code Frame Unit :=
  (enter p.locals).bind fun _ => ordinary p.before

theorem before_iff : Trace (before p) g () s ↔
    BlockBindings.Exec p.before (g.openBlock p.locals) .normal s := by
  rw [before,then_iff]
  constructor
  · rintro ⟨_,entered,body⟩
    cases Option.some.inj ((store_trace.mp entered).symm.trans (enter_eq ..))
    exact ordinary_iff.mp body
  · exact fun path => ⟨_,store_trace.mpr (enter_eq ..),ordinary_iff.mpr path⟩

def finish (p : BlockLeave.Program) (g : Frame) : Code Frame Unit :=
  .read fun u =>
    require (tests u.log = p.probes)
      (require (calls u.log = if p.helper then 1 else 0) (.write (restore g u) (.done ())))

theorem finish_iff {v} : Trace (finish p g) u () v ↔
    tests u.log = p.probes ∧ calls u.log = (if p.helper then 1 else 0) ∧ v = restore g u := by
  rw [Trace,trace_iff,finish,effect,← runs_iff,require_iff,require_iff,runs_iff,effect,effect]
  rw [Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]
  exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)

def evaluate (p : BlockLeave.Program) : Code Frame Unit :=
  (setup p.helper).bind fun _ => .read fun g =>
    (before p).bind fun _ => (cross p.middle).bind fun _ =>
      (ordinary p.after).bind fun _ => finish p g

theorem evaluate_iff {v} :
    Trace (evaluate p) (initial strict) () v ↔ BlockLeave.Effects strict p v := by
  rw [evaluate,then_iff]
  constructor
  · rintro ⟨g,hit,path⟩
    rw [Trace,trace_iff,effect,← trace_iff,← Trace,then_iff] at path
    obtain ⟨s,left,rest⟩ := path
    obtain ⟨t,middle,rest⟩ := then_iff.mp rest
    obtain ⟨u,right,done⟩ := then_iff.mp rest
    obtain ⟨checked,invoked,ret⟩ := finish_iff.mp done
    exact ⟨g,s,t,u,⟨setup_iff.mp hit,before_iff.mp left,cross_iff.mp middle,
      ordinary_iff.mp right,checked,invoked⟩,ret⟩
  · rintro ⟨g,s,t,u,w,rfl⟩
    refine ⟨g,setup_iff.mpr w.start,?_⟩
    rw [Trace,trace_iff,effect,← trace_iff,← Trace,then_iff]
    exact ⟨s,before_iff.mpr w.before,then_iff.mpr ⟨t,cross_iff.mpr w.cross,
      then_iff.mpr ⟨u,ordinary_iff.mpr w.after,finish_iff.mpr ⟨w.tests,w.calls,rfl⟩⟩⟩⟩

end JsProof.Test262.BlockLeaveComposition
