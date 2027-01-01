import FlowChainCons

/-!
Use the comparison at a source expression. The receiver theorem
accounts for argument effects after the getter and propagates an
exception from the invocation with its final heap.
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
  {e : Expr} {w u z : World}

theorem Matches.pair {A : Type} {act : Action A} {c : Objects.Completion A}
    {observed : Option (Objects.Outcome S A)}
    (ran : Runs sys act s (Observation.exit id c) t)
    (hit : observed = some (c,view t)) : Matches sys view id s act observed := by
  intro out h
  constructor
  · rintro ⟨q,other,rfl⟩
    obtain ⟨rfl,rfl⟩ := other.deterministic ran
    exact ⟨c,hit,rfl⟩
  · rintro ⟨d,eq,rfl⟩
    cases Option.some.inj (eq.symm.trans hit)
    exact ⟨_,ran,rfl⟩

/-- Start with a source reference, including a super reference. -/
theorem Aligned.expression (head : Runs sys (evaluate m e) w (.ok o) s)
    (same : Aligned sys view m ops s o p links steps) :
    Matches sys view id w (eval m (.chain e links)) (ChainFlow.run ops (view s) p steps) := by
  intro r h
  refine Iff.trans ?_ (same.matches_run r h)
  apply exists_congr
  intro t
  refine and_congr ?_ Iff.rfl
  rw [eval,evaluate,force,sequence_iff]
  constructor
  · intro ran
    obtain ⟨a,u,first,tail⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,rfl⟩ := first.deterministic head
    exact tail
  · exact fun tail => head.thenDo tail

/-- This theorem has no agreement assumptions on skipped operations. -/
theorem aligned_cut (read : Matches sys view id s (o.get m) (ChainFlow.load ops (view s) p))
    (getter : Runs sys (o.get m) s (.ok x) u) (missing : nullish x = true)
    (receiver : o.receiver = p.thisValue) (present : p.cutOff = false)
    (guarded : l.guarded = true) (continuous : ChainFlow.continuous steps = true) :
    Aligned sys view m ops s o p (l :: links) (.next l.guarded a :: steps) := by
  refine .step present receiver read continuous ?_ ?_ <;> intro _ _ got go <;>
    have eq := Except.ok.inj (got.deterministic getter).1 <;>
    rw [eq,guarded,missing] at go <;> cases go

theorem literal_cut (missing : nullish x = true)
    (guarded : l.guarded = true) (continuous : ChainFlow.continuous steps = true) :
    Matches sys view id s (eval m (.chain (.lit x) (l :: links)))
      (ChainFlow.run ops (view s) (.value x) (.next l.guarded a :: steps)) := by
  have same : Aligned sys view m ops s (.value x) (.value x)
      (l :: links) (.next l.guarded a :: steps) :=
    aligned_cut (Matches.pure (f := id) x) .done missing rfl rfl guarded continuous
  exact same.expression .done

theorem call_receiver {fn b raw self : Val} {args : List Expr} {vs : List Val} {code : A}
    {c : Objects.Completion Val}
    (ref : Runs sys (evaluate m e) s (.ok o) u) (receiver : o.receiver = self)
    (getter : Runs sys (o.get m) u (.ok fn) w)
    (read : ops.read (view u) b raw self = some (.normal fn,view w))
    (live : nullish fn = false)
    (argumentsRun : Runs sys (arguments m args) w (.ok vs) z)
    (actual : ops.arguments (view w) code = some (.normal vs,view z))
    (called : Runs sys (Act.invoke fn self vs) z (Observation.exit id c) t)
    (invoke : ops.invoke (view z) fn self vs = some (c,view t)) :
    Matches sys view id s (eval m (.chain e [.call true args]))
      (ChainFlow.run ops (view u) (.property b raw self) [.next true (.apply code)]) := by
  refine Matches.pair (t := t) (c := c) ?_ ?_
  · rw [eval,evaluate,force,sequence_iff]
    apply ref.thenDo
    change Runs sys (force m (chainLinks m o [.call true args])) u _ t
    rw [chainLinks,chainStep,force,sequence_iff]
    apply getter.thenDo
    rw [live,receiver]
    change Runs sys (Act.bind (Act.bind (chainAction m self (.call true args) fn) _) _) w _ t
    rw [sequence_iff,chainAction,rvalue,sequence_iff,sequence_iff]
    apply argumentsRun.thenDo
    cases c with
    | normal => exact called.thenDo .done
    | typeError | throwValue => exact .aborted called
  · rw [ChainFlow.call_receiver read actual (by rw [← nullish_eq]; exact live)]
    exact invoke

end JsProof.Flow.OptionalChain
