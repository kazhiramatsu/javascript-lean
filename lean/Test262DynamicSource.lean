import Test262DynamicSourceLoad

/-!
Catch or await the rejection of a single source-phase import. A certificate
must explain the conversion, every supplied file, the observed rejection
and the final jobs for both allowed host response timings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSource
open ModuleDynamic

def check (strict : Bool) : List Modules.File → Bool
  | [] => false
  | root :: deps =>
    match decode strict root.source with
    | none => false
    | some s =>
      let p := s.program
      match failure root.name p.argument deps with
      | none => false
      | some c =>
        converts s.operand p.argument && p.frame.entersOnce &&
          p.test.observes c && accepts p c true false && accepts p c true true

structure Proven (strict : Bool) (root : Modules.File) (deps : List Modules.File)
    (s : Script) (cause : Cause) : Prop where
  read : Reads strict root.source s
  entered : s.program.frame.entersOnce = true
  converted : Conversion s.operand s.program.argument (calls s.operand)
  rejected : Rejects root.name s.program.argument deps (requests s.program.argument) cause
  assertion : s.program.test.observes cause = true
  delivered : ∀ early, ∃ last, Success s.program cause early last

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root deps s cause, files = root :: deps ∧ Proven strict root deps s cause

theorem sound {strict files} (ok : check strict files = true) : Pass strict files := by
  cases files with
  | nil => contradiction
  | cons root deps =>
    rw [check] at ok
    split at ok
    next => contradiction
    next s read =>
      dsimp only at ok
      split at ok
      next => contradiction
      next c reason =>
        simp only [Bool.and_eq_true_iff] at ok
        obtain ⟨⟨⟨⟨arg,entered⟩,assertion⟩,late⟩,early⟩ := ok
        refine ⟨root,deps,s,c,rfl,decoded read,entered,converted arg,rejected reason,assertion,?_⟩
        intro now
        cases now
        · exact accepted late
        · exact accepted early

theorem both {files} (ok : check false files = true) : ∀ strict, Pass strict files := by
  intro strict
  apply sound
  cases strict with
  | false => exact ok
  | true =>
    cases files with
    | nil => contradiction
    | cons => simpa only [check,decode,Runtime.tokenize_strict] using ok

theorem Proven.complete {strict root deps s c} (h : Proven strict root deps s c) (early : Bool) :
    ∃ last, Success s.program c early last ∧ last.engine.queue = [] ∧
      last.assertions = [(c.reason,true)] ∧ last.reports = [ModuleDynamic.returned] ∧
      last.engine.unhandled = [] := by
  obtain ⟨last,done⟩ := h.delivered early
  exact ⟨last,done,done.no_more_jobs,done.observation.assertion,done.observation.reports,
    done.observation.handled⟩

theorem Proven.timings {strict root deps s c} (h : Proven strict root deps s c) :
    ∃ a b, Success s.program c true a ∧ Success s.program c false b ∧
      a.assertions = b.assertions ∧ a.reports = b.reports ∧
      a.resumed = b.resumed ∧ a.engine.unhandled = b.engine.unhandled := by
  obtain ⟨a,ha⟩ := h.delivered true
  obtain ⟨b,hb⟩ := h.delivered false
  exact ⟨a,b,ha,hb,ha.same_observations hb⟩

end JsProof.Test262.DynamicSource
