import PackagePruneState

/-!
Pruning preserves every prefix. No termination hypothesis, type test,
contract, fuel bound or reachability heuristic enters the simulation.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

variable {keep : List String} {x : String} {f : Function} {s t u : State}
  {source : Image} {subpath : String} {args : Args} {out : Completion} {tr : History}

theorem allowed_iff {p : Program} {c : Invocation} (mem : c.name ∈ keep) :
    Allowed (program p keep) c ↔ Allowed p c := by
  unfold Allowed
  rw [lookup_kept mem]

namespace Checked

variable (ok : Checked source subpath keep)

include ok in
theorem path_live (live : Live keep s) (steps : Path source.graph.program s t) :
    Live keep t := by
  induction steps with
  | refl => exact live
  | more edge _ ih => exact ih (ok.preserve live edge)

include ok in
theorem path_of_live (live : Live keep s) :
    Path (view source subpath keep).graph.program s t ↔ Path source.graph.program s t := by
  constructor
  · intro steps
    induction steps with
    | refl => exact .refl
    | more edge _ ih =>
      have step := (step_iff_of_live (p := source.graph.program) live).mp edge
      exact .more step (ih (ok.preserve live step))
  · intro steps
    induction steps with
    | refl => exact .refl
    | more edge _ ih =>
      exact .more ((step_iff_of_live live).mpr edge) (ih (ok.preserve live edge))

include ok in
theorem run_of_live (live : Live keep s) (fuel : Nat) :
    run (view source subpath keep).graph.program fuel s = run source.graph.program fuel s := by
  change run (program source.graph.program keep) fuel s = _
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,run,tick_eq _ live]
    cases edge : tick source.graph.program s with
    | none => rfl
    | some next => exact ih (ok.preserve live (tick_spec.mpr edge))

variable (hit : lookup (view source subpath keep).graph.program x = some f)

include ok hit

theorem step_iff (before : Path source.graph.program (start f args) t) :
    Step (view source subpath keep).graph.program t u ↔ Step source.graph.program t u :=
  step_iff_of_live (ok.path_live (ok.start_live hit _) before)

theorem path_iff : Path (view source subpath keep).graph.program (start f args) t ↔
    Path source.graph.program (start f args) t :=
  ok.path_of_live (ok.start_live hit args)

theorem run_eq (args : Args) (fuel : Nat) :
    run (view source subpath keep).graph.program fuel (start f args) =
      run source.graph.program fuel (start f args) :=
  ok.run_of_live (ok.start_live hit args) fuel

theorem execution_iff :
    Exec (view source subpath keep).graph.program (start f args) out tr ↔
      Exec source.graph.program (start f args) out tr :=
  ok.path_iff hit

theorem completion_iff :
    (∃ calls, Exec (view source subpath keep).graph.program (start f args) out calls) ↔
    (∃ calls, Exec source.graph.program (start f args) out calls) :=
  ⟨fun ⟨calls,h⟩ => ⟨calls,(ok.execution_iff hit).mp h⟩,
   fun ⟨calls,h⟩ => ⟨calls,(ok.execution_iff hit).mpr h⟩⟩

theorem reach_iff {W : Type} {host : Host W} {initial world : W} {events : List String} :
    Reach (view source subpath keep).graph.program host (start f args) initial t world events ↔
    Reach source.graph.program host (start f args) initial t world events := by
  constructor
  · intro h
    suffices Reach source.graph.program host (start f args) initial t world events ∧ Live keep t from
      this.1
    induction h with
    | start => exact ⟨.start,ok.start_live hit args⟩
    | step _ edge ih =>
      have step := (step_iff_of_live (p := source.graph.program) ih.2).mp edge
      exact ⟨.step ih.1 step,ok.preserve ih.2 step⟩
  · intro h
    suffices Reach (view source subpath keep).graph.program host (start f args) initial
        t world events ∧ Live keep t from this.1
    induction h with
    | start => exact ⟨.start,ok.start_live hit args⟩
    | step _ edge ih =>
      exact ⟨.step ih.1 ((step_iff_of_live ih.2).mpr edge),ok.preserve ih.2 edge⟩

theorem respect_iff : CallsRespect (view source subpath keep).graph.program (start f args) ↔
    CallsRespect source.graph.program (start f args) := by
  constructor
  · intro law t path c mem
    have known := (ok.path_live (ok.start_live hit _) path).history c mem
    exact (allowed_iff known).mp (law t ((ok.path_iff hit).mpr path) c mem)
  · intro law t path c mem
    have original := (ok.path_iff hit).mp path
    have known := (ok.path_live (ok.start_live hit _) original).history c mem
    exact (allowed_iff known).mpr (law t original c mem)

theorem valid_iff :
    Valid (view source subpath keep).graph.program f ↔ Valid source.graph.program f := by
  constructor
  · intro h
    refine ⟨h.1,fun vs input => ?_⟩
    obtain ⟨calls,out,log,post,ran,_⟩ := h.2 vs input
    have exec := (ok.execution_iff hit).mp ran
    exact ⟨(ok.respect_iff hit).mp calls,out,log,post,exec,fun _ => reproduce exec⟩
  · intro h
    refine ⟨h.1,fun vs input => ?_⟩
    obtain ⟨calls,out,log,post,ran,_⟩ := h.2 vs input
    have exec := (ok.execution_iff hit).mpr ran
    exact ⟨(ok.respect_iff hit).mpr calls,out,log,post,exec,fun _ => reproduce exec⟩

theorem counterexample_iff :
    Counterexample (view source subpath keep).graph.program f args out ↔
    Counterexample source.graph.program f args out := by
  unfold Counterexample
  rw [ok.completion_iff hit]

end Checked
end JsProof.PackagePrune
