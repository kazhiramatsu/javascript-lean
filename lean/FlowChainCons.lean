import FlowChainLink

/-!
Link a continuous optional chain to the existing Test262 machine.
A comparison supplies operations at reachable worlds, never a premise
that the final evaluations coincide. Reaching a getter is independent
of reaching its key, its arguments or its method body.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.OptionalChain
open Test262
open Objects.Compound (chain)
variable {S I A : Type} {sys : Machine} {view : World → Objects.Heap S}
  {ops : Test262.ChainFlow.Ops S I A} {m : Module} {s t : World} {x : Val}
  {o : Operand} {p : Test262.ChainFlow.Place} {l : ChainLink}
  {a : Test262.ChainFlow.Action I A}

variable {links : List ChainLink} {steps : List (ChainFlow.Link I A)}

/-- Evaluations agree on GetValue and on the operations that can run
after the guard. Suppressed suffixes require no operational witnesses. -/
inductive Aligned (sys : Machine) (view : World → Objects.Heap S)
    (m : Module) (ops : ChainFlow.Ops S I A) :
    World → Operand → ChainFlow.Place → List ChainLink → List (ChainFlow.Link I A) → Prop where
  | last {s : World} {o : Operand} {p : ChainFlow.Place}
      (read : Matches sys view id s (o.get m) (ChainFlow.load ops (view s) p)) :
      Aligned sys view m ops s o p [] []
  | step {s : World} {o : Operand} {p : ChainFlow.Place} {l : ChainLink}
      {a : ChainFlow.Action I A} {links : List ChainLink} {steps : List (ChainFlow.Link I A)}
      (initial : p.cutOff = false) (receiver : o.receiver = p.thisValue)
      (same : Matches sys view id s (o.get m) (ChainFlow.load ops (view s) p))
      (continuous : ChainFlow.continuous steps = true)
      (hooks : ∀ x u, Runs sys (o.get m) s (.ok x) u → (l.guarded && nullish x) = false →
        Hooks sys view m ops u p.thisValue x l a)
      (tail : ∀ x u, Runs sys (o.get m) s (.ok x) u → (l.guarded && nullish x) = false →
        ∀ q t, ChainFlow.perform ops p x (view u) a = some (.normal q,view t) →
          Runs sys (chainAction m p.thisValue l x) u (.ok (result q)) t →
          Aligned sys view m ops t (result q) q links steps) :
      Aligned sys view m ops s o p (l :: links) (.next l.guarded a :: steps)

theorem Aligned.matches_run (same : Aligned sys view m ops s o p links steps) :
    Matches sys view id s (force m (chainLinks m o links)) (ChainFlow.run ops (view s) p steps) := by
  induction same with
  | last read => exact read
  | @step s o p l a links steps initial receiver read continuous hooks _ ih =>
    rw [chainLinks,chainStep,receiver,ChainFlow.run,ChainFlow.step,initial]
    change Matches sys view id s (Act.bind (Act.bind (o.get m) _) _)
      (chain (chain (ChainFlow.load ops (view s) p) _) _)
    rw [chain_assoc]
    refine Matches.weaken ?_ (fun _ _ => sequence_iff)
    refine read.bind ?_
    intro x u _ got
    dsimp only [id]
    rw [← nullish_eq]
    cases cut : l.guarded && nullish x with
    | true =>
      change Matches sys view id u (Act.pure .undef) (ChainFlow.run ops (view u) .cut steps)
      rw [ChainFlow.after_cut ops (view u) continuous]
      exact Matches.pure (f := id) Objects.Value.undef
    | false =>
      refine Matches.weaken ?_ (fun _ _ => sequence_iff)
      refine (hooks x u got cut).match_action.bind ?_
      exact ih x u got cut

theorem Aligned.runs_iff (same : Aligned sys view m ops s o p links steps)
    (r : Reply) (h : Objects.Heap S) :
    (∃ t, Runs sys (force m (chainLinks m o links)) s r t ∧ view t = h) ↔
      ∃ c, ChainFlow.Runs ops (view s) p steps (c,h) ∧ Observation.exit id c = r :=
  (same.matches_run r h).trans (exists_congr fun _ => and_congr ChainFlow.run_iff Iff.rfl)

end JsProof.Flow.OptionalChain
