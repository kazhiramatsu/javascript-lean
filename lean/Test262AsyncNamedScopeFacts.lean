import Test262AsyncNamedScopeTrace

/-!
Any assignment site and every choice of invocation form. Success is possible precisely when the client's expected exception shape agrees with strict mode. The exact queue budget is derived independently from the observed event list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
def expectedEvents (asyncFlag generator strict : Bool) : List Event :=
  let start := if generator then [Event.suspendedStart,.advance,.enter] else [.enter]
  let wait := if asyncFlag && generator && !strict then [Event.awaitReturn] else []
  let comparison := if strict then Event.caught else .returned
  let finish := if asyncFlag then [Event.done] else []
  start ++ wait ++ [comparison,.checkCount] ++ finish

theorem exact_events (strict : Bool) (p : Program) :
    run strict p =
      if p.catchError = strict then some (expectedEvents p.asynchronous p.generator strict)
      else none := by
  obtain ⟨a,g,site,c⟩ := p
  rw [run,perform_eq]
  cases strict <;> cases a <;> cases g <;> cases c <;> rfl

theorem run_iff {strict : Bool} {p : Program} {es : List Event} :
    run strict p = some es ↔
      p.catchError = strict ∧ es = expectedEvents p.asynchronous p.generator strict := by
  rw [exact_events]
  by_cases signal : p.catchError = strict
  · rw [ite_eq_left signal]
    exact ⟨fun h => ⟨signal,(Option.some.inj h).symm⟩,
      fun h => congrArg some h.2.symm⟩
  · rw [ite_eq_right signal]
    exact ⟨(fun h => nomatch h),fun h => False.elim (signal h.1)⟩

theorem launch_events (g : Bool) (r : Report) {m : Machine} (started : prepare g r = some m) :
    m.events = [if g then .suspendedStart else .enter] ∧
    m.world.unhandled = [] := by
  obtain ⟨_,e⟩ := r
  cases g <;> cases e with
  | threwTypeError => cases started; exact ⟨rfl,rfl⟩
  | returned d => cases d <;> cases started <;> exact ⟨rfl,rfl⟩

theorem async_exact (strict g : Bool) (site : Site) :
    ∃ r initial last,
      perform strict site = some r ∧ prepare g r = some initial ∧
      Execution g strict r (jobs g strict) initial last ∧
      Quiescent last ∧ last.events = expectedEvents true g strict ∧
      ∀ n final, Execution g strict r n initial final → n = jobs g strict ∧ final = last := by
  have runOK : run strict ⟨true,g,site,strict⟩ = some (expectedEvents true g strict) :=
    run_iff.mpr ⟨rfl,rfl⟩
  rw [run,perform_eq] at runOK
  let r : Report := (1,if strict then .threwTypeError else .returned .self)
  change (prepare g r >>= fun m => trace g strict r (jobs g strict) m) = _ at runOK
  cases prepared : prepare g r with
  | none => rw [prepared] at runOK; cases runOK
  | some m =>
    rw [prepared] at runOK
    change trace g strict r (jobs g strict) m = _ at runOK
    obtain ⟨last,execution,events⟩ := trace_iff.mp runOK
    exact ⟨r,m,last,perform_eq strict site,prepared,execution,execution.complete,
      events,fun _ _ other => other.unique_cost execution⟩

theorem return_cost (site : Site) :
    jobs true false = jobs true true + 1 ∧
      run false ⟨true,true,site,false⟩ =
        some [.suspendedStart,.advance,.enter,.awaitReturn,.returned,.checkCount,.done] ∧
      run true ⟨true,true,site,true⟩ =
        some [.suspendedStart,.advance,.enter,.caught,.checkCount,.done] :=
  ⟨rfl,run_iff.mpr ⟨rfl,rfl⟩,run_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.AsyncNamedScope
