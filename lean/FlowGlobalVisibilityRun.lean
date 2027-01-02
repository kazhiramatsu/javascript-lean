import FlowGlobalVisibilityChecks
import FlowGlobalVisibilityWalk

/-!
The execution witnesses every write in the enumeration. Its final
store is part of the result. The chosen loop bound and the host hooks
do not distinguish two complete runs on the projected realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

def execute (call : Hook) (p : Script) (strict : Bool) (fuel : Nat) :
    Code Store (Objects.Completion V) :=
  if p.loop then
    (Flow.ForInLoop.walk (visit call (p.binding strict) 0 p.tests) fuel
      (Objects.ForIn.start 0)).bind fun _ => .done (.normal .undef)
  else (checks call p.tests).bind fun _ => .done (.normal .undef)

def run (call : Hook) (p : Script) (strict : Bool) (ids : Addresses) (fn : ObjectId) (fuel : Nat) :=
  (setup call p strict ids fn).bind fun _ => execute call p strict fuel

def EndsAt (call : Hook) (p : Script) (strict : Bool) (ids : Addresses) (fn : ObjectId)
    (out : Objects.Completion V) (t : Store) :=
  ∃ fuel, Trace (run call p strict ids fn fuel) (ObjectAt {}) out t

variable {out : Objects.Completion V}

theorem run_iff (known : Known p.tests) :
    EndsAt call p strict ids fn out t ↔ GlobalVisibility.Executes p strict ids fn (out,t) := by
  have installed := GlobalVisibility.initial p strict ids fn known
  obtain ⟨_,ends⟩ := GlobalVisibility.ends p strict ids fn
  have start := store_trace.mpr (setup_eq call p strict ids fn (ObjectAt {}))
  constructor
  · rintro ⟨fuel,ran⟩
    rw [run,then_iff] at ran
    obtain ⟨u,built,rest⟩ := ran
    have eq := (AnnexEvalComposition.unique built start).2
    subst u
    cases loop : p.loop with
    | false =>
      rw [execute,ite_eq_right (by rw [loop];decide),then_iff] at rest
      obtain ⟨last,checked,closed⟩ := rest
      obtain ⟨rfl,rfl⟩ := done_iff.mp closed
      have same := (AnnexEvalComposition.unique checked
        (store_trace.mpr (checks_ok call installed.checked))).2
      subst last
      exact .probes loop installed.checked
    | true =>
      rw [execute,ite_eq_left loop,bind_iff] at rest
      obtain ⟨keys,last,walked,closed⟩ := rest
      obtain ⟨rfl,rfl⟩ := done_iff.mp closed
      have ready := GlobalVisibility.bound loop strict ids fn
      have played := (visits_iff (call:=call) ends ready installed.hidden).mp ⟨fuel,walked⟩
      exact .enumerate loop played (GlobalVisibility.after ready played)
  · intro ran
    cases ran with
    | probes loop valid =>
      refine ⟨0,then_iff.mpr ⟨_,start,?_⟩⟩
      rw [execute,ite_eq_right (by rw [loop];decide),then_iff]
      exact ⟨_,store_trace.mpr (checks_ok call valid),done_iff.mpr ⟨rfl,rfl⟩⟩
    | enumerate loop played _ =>
      have ready := GlobalVisibility.bound loop strict ids fn
      obtain ⟨fuel,walked⟩ := (visits_iff (call:=call) ends ready installed.hidden).mpr played
      refine ⟨fuel,then_iff.mpr ⟨_,start,?_⟩⟩
      rw [execute,ite_eq_left loop,bind_iff]
      exact ⟨_,_,walked,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem deterministic {other : Hook} {final : Objects.Completion V} {u : Store}
    (known : Known p.tests) (a : EndsAt call p strict ids fn out t)
    (b : EndsAt other p strict ids fn final u) : out = final ∧ t = u := by
  have first := (run_iff known).mp a
  have second := (run_iff known).mp b
  cases first with
  | probes loop _ =>
    cases second with
    | probes => exact ⟨rfl,rfl⟩
    | enumerate bad => rw [loop] at bad;contradiction
  | enumerate loop left _ =>
    cases second with
    | probes bad => rw [loop] at bad;contradiction
    | enumerate _ right _ => exact ⟨rfl,(left.1.deterministic right.1).2⟩

end JsProof.Test262.GlobalVisibilityComposition
