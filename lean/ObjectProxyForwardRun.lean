import ObjectProxyForward

/-!
Run one endpoint after zero or more absent traps. The method's
operands are captured by the two continuations and never replaced
by the intervening proxies. Prove compatibility with dispatch when
there is only one live layer and the target remains ordinary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

variable {A : Type}

def invoke (base : Direct S A) (trap : Trapped S A) :
    Endpoint → Heap S → Option (Outcome S A)
  | .ordinary i,h => base h i
  | .trap f owner target,h => trap h f owner target

def through (links : Links S) (lookup : Lookup S) (base : Direct S A)
    (trap : Trapped S A) (fuel : Nat) : Direct S A := fun h i => do
  let arrived ← route links lookup fuel h i
  arrived.bind (invoke base trap)

def Dispatched (links : Links S) (lookup : Lookup S) (base : Direct S A)
    (trap : Trapped S A) (fuel : Nat) (h : Heap S) (i : ObjectId) (out : Outcome S A) : Prop :=
  ∃ n entry, n ≤ fuel ∧ Reaches links lookup h i n entry ∧
    entry.bind (invoke base trap) = some out

variable {links : Links S} {lookup : Lookup S} {base : Direct S A} {trap : Trapped S A}
  {fuel : Nat} {h t : Heap S} {i target owner f : ObjectId} {out : Outcome S A}

theorem through_iff :
    through links lookup base trap fuel h i = some out ↔
    Dispatched links lookup base trap fuel h i out := by
  unfold through
  constructor
  · intro eq
    cases ran : route links lookup fuel h i with
    | none => rw [ran] at eq; cases eq
    | some entry =>
      rw [ran] at eq
      obtain ⟨n,small,path⟩ := route_iff.mp ran
      exact ⟨n,entry,small,path,eq⟩
  · rintro ⟨_,_,le,path,ok⟩
    rw [path.run le]
    exact ok

theorem only_ordinary (plain : links h i = .ordinary) :
    through links lookup base trap (fuel+1) h i = base h i := by
  rw [through,route,plain];rfl

theorem only_revoked (dead : links h i = .revoked) :
    through links lookup base trap (fuel+1) h i = some (.typeError,h) := by
  rw [through,route,dead];rfl

theorem only_target (live : links h i = .live target owner)
    (miss : lookup h owner = some (.normal none,t)) :
    through links lookup base trap (fuel+1) h i = through links lookup base trap fuel t target := by
  rw [through,absent live miss];rfl

theorem only_trap (live : links h i = .live target owner)
    (pick : lookup h owner = some (.normal (some f),t)) :
    through links lookup base trap (fuel+1) h i = trap t f owner target := by
  rw [through,selected live pick];rfl

theorem lookup_exception (live : links h i = .live target owner)
    (bad : lookup h owner = some (.throwValue e,t)) :
    through links lookup base trap (fuel+1) h i = some (.throwValue e,t) := by
  rw [through,route]; simp only [live,bad];rfl

theorem compatible {ops : Hooks S} {method : Method}
    (live : ops.link h i = .live target owner)
    (plain : ops.link h target = .ordinary)
    (stable : ops.link (ops.lookup h owner method).2 target = .ordinary)
    (fuel : Nat) :
    through ops.link (fun u k => some (ops.lookup u k method)) base trap (fuel+2) h i =
      dispatch ops method base trap h i := by
  rw [through,route,dispatch]
  simp only [live,plain]
  cases got : ops.lookup h owner method with
  | mk tag next =>
    rw [got] at stable
    cases tag with
    | typeError | throwValue => rfl
    | normal x =>
      cases x with
      | some => rfl
      | none =>
        exact only_ordinary (links := ops.link) (lookup := fun u k => some (ops.lookup u k method))
          (base := base) (trap := trap) (fuel := fuel) stable

end JsProof.Objects.Proxies.Forward
