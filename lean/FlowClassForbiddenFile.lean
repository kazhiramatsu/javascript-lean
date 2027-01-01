import FlowClassForbiddenCall
import Test262ClassForbiddenFacts

/-!
Script scope validation precedes the call. The last assertion reads
the counter after the body. Admissible extensions are quantified outside
the trace, so the machine cannot choose a convenient host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.RestrictedFlow
open Restricted
open Flow (Runs)

variable {p : Restricted.Program} {s t : World} {seen : Seen} {host : Own}

def scriptBody (p : Restricted.Program) : Task Seen :=
  (require (p.scoped = true)).bind fun _ =>
  (invoke p.method p.probe p.call).bind fun observed =>
  .read fun afterCall =>
  (require (afterCall.count = p.final)).bind fun _ => .done observed

def initial (p : Restricted.Program) (host : Own) : World := ⟨host,p.initial⟩

def Execution (p : Restricted.Program) (host : Own) (seen : Seen) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (scriptBody p) (initial p host))
    (Flow.VM.start (.done seen) t)

theorem execution_iff :
    Execution p host seen t ↔ Finished p host ∧
      projection p.call.action = seen ∧ final (initial p host) p.probe = t := by
  rw [Execution,Flow.VM.execution_iff,scriptBody,require_bind,Runs.bind_iff]
  constructor
  · rintro ⟨valid,_,_,call,check⟩
    obtain ⟨entered,body,rfl⟩ := invoke_iff.mp call
    obtain ⟨ok,small,rfl⟩ := body_iff.mp body
    rw [Runs.read_iff,require_bind,Runs.done_iff] at check
    obtain ⟨count,rfl,rfl⟩ := check
    exact ⟨⟨valid,entered,ok,small,count⟩,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨ok.names,_,_,invoke_iff.mpr
      ⟨ok.invocation,body_iff.mpr ⟨ok.assertions,ok.exactRange,rfl⟩,rfl⟩,
      Runs.read_iff.mpr (require_bind.mpr ⟨ok.count,.done⟩)⟩

theorem composed {k : Seen → Task Unit} :
    Flow.VM.Trace expand (Flow.VM.start ((scriptBody p).bind k) (initial p host))
      (Flow.VM.start (.done ()) t) ↔
    Finished p host ∧ Flow.VM.Trace expand
      (Flow.VM.start (k (projection p.call.action)) (final (initial p host) p.probe))
      (Flow.VM.start (.done ()) t) := by
  rw [Flow.VM.execution_iff,Runs.bind_iff,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨ok,rfl,rfl⟩ := execution_iff.mp (Flow.VM.execution_iff.mpr first)
    exact ⟨ok,last⟩
  · rintro ⟨ok,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp (execution_iff.mpr ⟨ok,rfl,rfl⟩),last⟩

def Finishes (p : Restricted.Program) (host : Own) := ∃ seen t, Execution p host seen t

theorem finishes_iff : Finishes p host ↔ Finished p host := by
  constructor
  · rintro ⟨_,_,run⟩; exact (execution_iff.mp run).1
  · exact fun ok => ⟨_,_,execution_iff.mpr ⟨ok,rfl,rfl⟩⟩

def Success (p : Restricted.Program) (strict : Bool) : Prop :=
  ∀ host, Own.Allowed host strict p.method.strict → Finishes p host

theorem success_iff {strict : Bool} : Success p strict ↔ p.Success strict := by
  constructor
  · intro all
    exact ⟨finishes_iff.mp (all _ (Own.standard _ _)),
      fun h ok => finishes_iff.mp (all h ok)⟩
  · exact fun all h ok => finishes_iff.mpr (all.2 h ok)

theorem standard : Success p true ↔ Finishes p .absent := by
  constructor
  · exact fun all => all _ (Own.standard _ _)
  · intro ok host allowed
    cases allowed.1 rfl
    exact ok

theorem sloppy : p.check = true ↔ Success p false := p.sloppy_iff.trans success_iff.symm

theorem counterexample (refuted : p.check = false) : ¬ Finishes p alternative := by
  intro finished
  have ok := finishes_iff.mp finished
  have valid : p.check = true := by
    rw [Restricted.Program.check,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨⟨⟨ok.names,(enters_iff _ _).mpr ok.invocation⟩,decide_eq_true ok.exactRange⟩,
      decide_eq_true ok.count⟩,?_⟩
    have passed := ok.assertions
    cases probe : p.probe with
    | direct k expected =>
      rw [probe,Probe.Passed,p.method.not_own] at passed
      cases passed
      rfl
    | indirect b =>
      rw [probe,Probe.Passed] at passed
      exact Indirect.detect passed
  rw [refuted] at valid
  cases valid

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Restricted.lexAll strict effective ts ∧
    Restricted.parse ts = some p ∧ Success p strict

theorem pass_iff {strict effective} :
    Pass strict effective ↔ Restricted.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.RestrictedFlow
