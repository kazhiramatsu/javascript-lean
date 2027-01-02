import JModelReadProgram
import Test262IteratorGuard

/-!
The first failing RangeError check stops this harness. The result is
different from a blocked operation. Both editions read exactly the same
program when proving a separation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorGuardScript
open Test262 IteratorGuard Flow.Linear
open Objects.Iteration.Guard (Edition)
variable {ed : Edition} {h z : IteratorGuard.State} {xs ys : List Cmd}
  {v : Verdict} {issue : Issue} {helper strict : Bool} {src : String}

def batch (ed : Edition) : List Cmd → Code IteratorGuard.State Verdict
  | [] => .done .pass
  | cmd :: rest =>
    (Flow.Plan.action (fun s => command ed s cmd) "unsupported iterator operation").bind
      fun outcome => match outcome with
      | .pass => batch ed rest
      | .fails why => .done (.fails why)

theorem executes (ed : Edition) (h : IteratorGuard.State) (xs : List Cmd) :
    effect (batch ed xs) h = IteratorGuard.run ed h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons c rest ih =>
    rw [batch,sequence,action,IteratorGuard.run]
    cases command ed h c with
    | none => rfl
    | some pair =>
      obtain ⟨tag,next⟩ := pair
      cases tag with
      | pass => exact ih _
      | fails => rfl

theorem trace_iff :
    ReadProgram.Trace (batch ed xs) h v z ↔ IteratorGuard.Trace ed h xs v z := by
  rw [ReadProgram.Trace,Flow.Linear.trace_iff,executes,IteratorGuard.Trace.run_iff]

theorem stop (tr : ReadProgram.Trace (batch ed xs) h (.fails issue) z) :
    ReadProgram.Trace (batch ed (xs ++ ys)) h (.fails issue) z := by
  apply trace_iff.mpr
  have trace := trace_iff.mp tr
  clear tr
  induction xs generalizing h with
  | nil => cases trace
  | cons x rest ih =>
    cases trace with
    | stop bad => exact .stop bad
    | next head tail => exact .next head (ih tail)

theorem witness (tr : ReadProgram.Trace (batch ed xs) h (.fails issue) z) :
    ∃ prior action tail t out,
      xs = prior ++ .check action (some "RangeError") :: tail ∧
      ReadProgram.Trace (batch ed prior) h .pass t ∧ Executed ed t action out ∧
      diagnose action (some "RangeError") out = some (.fails issue) ∧ z.heap = out.2 := by
  obtain ⟨prior,op,tail,t,out,eq,before,called,bad,last⟩ := (trace_iff.mp tr).witness
  exact ⟨prior,op,tail,t,out,eq,trace_iff.mpr before,called,bad,last⟩

def Script (helper : Bool) := ReadProgram.File lexAll parse (fun p => batch .fixed p.body) {}
  (fun p v _ => p.helper = helper ∧ v = .pass)

theorem file : IteratorGuard.Pass helper strict src ↔ Script helper strict src := by
  rw [Script,ReadProgram.file_iff]
  constructor
  · rintro ⟨ts,p,read,parsed,flag,t,run⟩
    exact ⟨ts,p,read,parsed,.pass,t,trace_iff.mpr run,flag,rfl⟩
  · rintro ⟨ts,p,read,parsed,_,t,run,flag,rfl⟩
    exact ⟨ts,p,read,parsed,flag,t,trace_iff.mp run⟩

def Draft (helper : Bool) (issue : Issue) :=
  ReadProgram.File lexAll parse (fun p => batch .draft p.body) {}
    (fun p v _ => p.helper = helper ∧ v = .pass ∧
      ∃ z, ReadProgram.Trace (batch .fixed p.body) {} (.fails issue) z)

theorem separated : IteratorGuard.DraftPass helper issue strict src ↔
    Draft helper issue strict src := by
  rw [Draft,ReadProgram.file_iff]
  constructor
  · rintro ⟨ts,p,read,parsed,flag,⟨t,ok⟩,⟨u,failed,_⟩,_⟩
    exact ⟨ts,p,read,parsed,.pass,t,trace_iff.mpr ok,flag,rfl,u,trace_iff.mpr failed⟩
  · rintro ⟨ts,p,read,parsed,_,t,run,flag,rfl,u,failure⟩
    have failed := trace_iff.mp failure
    refine ⟨ts,p,read,parsed,flag,⟨t,trace_iff.mp run⟩,⟨u,failed,failed.witness⟩,?_⟩
    rintro ⟨_,_,normal⟩
    exact failed.exclusive normal

end JsProof.JSCert.Registered.IteratorGuardScript
