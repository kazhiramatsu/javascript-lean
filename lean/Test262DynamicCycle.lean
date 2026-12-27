import Test262DynamicCycleClient

/-!
The profile admits exactly one Script and five modules. Both dynamic paths are attested by the Script. Static edges and evaluation actions are attested by the modules. The same graph yields the same exception object in both completion records for the sixteenth edition and the compared draft.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Modules (File)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok)

def program (caller : File) (fs : Files) : Option Program := do
  let p ← script false caller.source
  guard (decide (Modules.Parse.ascii p.first.path = some fs.entry.name))
  guard (decide (Modules.Parse.ascii p.next.path = some fs.c.name))
  let msg ← parseGraph caller.name fs
  guard (decide (msg = p.expected))
  pure p

def check : List File → Bool
  | [caller,m,b,c,a,x] => (program caller ⟨m,b,c,a,x⟩).isSome
  | _ => false

structure Completed (strict : Bool) (caller : File) (fs : Files) (p : Program) : Prop where
  reads : Parsed strict caller.source p
  entry : Modules.Parse.ascii p.first.path = some fs.entry.name
  retry : Modules.Parse.ascii p.next.path = some fs.c.name
  graph : Linked caller.name fs p.expected
  execution : ∀ e, ∃ r, run e p p.expected = some r ∧ Observed e p p.expected r

theorem complete {caller fs p} (h : program caller fs = some p) (strict : Bool) :
    Completed strict caller fs p := by
  unfold program at h
  obtain ⟨q,source,h⟩ := bind_some_iff.mp h
  obtain ⟨_,one,h⟩ := bind_some_iff.mp h
  obtain ⟨_,two,h⟩ := bind_some_iff.mp h
  obtain ⟨msg,valid,h⟩ := bind_some_iff.mp h
  obtain ⟨_,same,h⟩ := bind_some_iff.mp h
  cases h
  have eq : msg = p.expected := of_decide_eq_true (guard_ok same)
  subst msg
  exact ⟨both source strict,of_decide_eq_true (guard_ok one),of_decide_eq_true (guard_ok two),
    linked valid,fun e => observed e _⟩

-- These editions agree on the entire observations for every admitted
-- caller. The redirect rule that differs has a nonempty root here.
theorem agree (p : Program) : run .es2025 p p.expected = run .draft p p.expected := by
  rw [run,run,thrown]
  rfl

theorem Completed.identical {strict caller fs p} (h : Completed strict caller fs p) :
    ∃ r, (∀ e, run e p p.expected = some r ∧ Observed e p p.expected r) ∧
      r.first = .object 11 ∧ r.later = r.first ∧ r.state.tasks.unhandled = [] := by
  obtain ⟨r,first,obs⟩ := h.execution .es2025
  refine ⟨r,?_,obs.caughtMain,obs.caughtC,?_⟩
  · intro e
    cases e with
    | es2025 => exact ⟨first,obs⟩
    | draft =>
      obtain ⟨t,next,o⟩ := h.execution .draft
      have eq := Option.some.inj (first.symm.trans ((agree p).trans next))
      subst t
      exact ⟨next,o⟩
  · rw [obs.final]
    exact obs.reentry.finished.2

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ caller fs p, files = [caller,fs.entry,fs.b,fs.c,fs.a,fs.x] ∧ Completed strict caller fs p

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  unfold check at ok
  split at ok
  · rename_i caller m b c a x
    let fs : Files := ⟨m,b,c,a,x⟩
    change (program caller fs).isSome = true at ok
    cases read : program caller fs with
    | none => rw [read] at ok;cases ok
    | some p => exact fun strict => ⟨caller,fs,p,rfl,complete read strict⟩
  · cases ok

end JsProof.Test262.DynamicCycle
