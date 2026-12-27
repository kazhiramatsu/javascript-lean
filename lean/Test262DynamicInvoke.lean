import Test262DynamicInvokeRead
import Test262DynamicInvokeRun

/-!
Dynamic imports followed by calls or tagged templates. The entire Script is consumed and each callback throws synchronously. One empty dependency is linked and evaluated. All the created promises eventually fulfill with the shared namespace, independently of their host reply order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke
open Modules (File)
open DynamicActive (target Available Batch Tasks prepare deliver)

def check : List File → Bool
  | [root,dep] =>
    match Read.decode root.source with
    | some (p :: ps) => target root dep && (p :: ps).all (valid dep.name)
    | _ => false
  | _ => false

def Fulfilled (s : Tasks) (ids : List Nat) : Prop :=
  ∃ t, deliver s (ids.map reply) = some t ∧ t.fresh = s.fresh ∧
    t.queue = [] ∧ t.unhandled = [] ∧ ∀ i, i < t.fresh → Settled t i

structure Completed (strict : Bool) (root dep : File) (ps : List Probe) (s : Batch) : Prop where
  code : Read.Parsed strict root.source ps
  graph : Available root dep
  script : Asserts strict {} ps s ps.length
  calls : s.tasks.fresh = ps.length
  effects : Ready dep.name s
  everyOrder : ∀ ids, Covers s.tasks ids → Fulfilled s.tasks ids

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root dep ps s, files = [root,dep] ∧ Completed strict root dep ps s

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [check] at ok
    cases got : Read.decode root.source with
    | none => rw [got] at ok; cases ok
    | some ps =>
      cases ps with
      | nil => rw [got] at ok; cases ok
      | cons p ps =>
        rw [got] at ok
        change (_ && (p :: ps).all (valid dep.name)) = true at ok
        rw [Bool.and_eq_true] at ok
        have effects := (initial dep.name).after ok.2
        refine ⟨root,dep,p :: ps,_,rfl,Read.parsed got (by intro e; cases e) strict,
          DynamicActive.available ok.1,asserts strict {} _,?_,effects,effects.quiet.complete⟩
        exact (count {} _).trans (Nat.zero_add _)

theorem Completed.observed {strict root dep ps s} (h : Completed strict root dep ps s) :
    s.requests.length = ps.length ∧ 0 < ps.length ∧
    ∃ replies t, prepare (.file dep.name) s.requests = some replies ∧
      deliver s.tasks replies = some t ∧ t.queue = [] ∧ t.unhandled = [] ∧
      ∀ i, i < ps.length → t.lookup i = some (.settled answer) := by
  obtain ⟨t,done,counts,noJobs,quiet,all⟩ := h.everyOrder _ (chronological s.tasks)
  have positive : 0 < ps.length := by
    have nonempty := h.code.nonempty
    cases ps with
    | nil => exact False.elim (nonempty rfl)
    | cons => exact Nat.zero_lt_succ _
  exact ⟨h.effects.size.trans h.calls,positive,_,t,h.effects.matchFiles,done,noJobs,quiet,
    fun i lt => all i (by rw [counts,h.calls]; exact lt)⟩

end JsProof.Test262.DynamicInvoke
