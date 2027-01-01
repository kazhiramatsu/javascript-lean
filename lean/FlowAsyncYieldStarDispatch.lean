import FlowAsyncYieldStarObserve

/-! Resume the operation identified by the head of the actual FIFO.
    A snapshot records the event count at the end of the synchronous
    part of each handler, before issuing its promise operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


def handle (p : AsyncYieldStar.Program) (fresh : Nat) : Job → Code Commands
  | (.resumeReturn req,.fulfilled (.scalar v)) =>
    data fun d => fetch (d.running req) fun active =>
      demand (active.round.request.method = .leave ∧ active.round.request.input = v)
        (delegate p fresh req .leave v)
  | (.assimilate cap id fn index,.fulfilled (.scalar .undef)) =>
    (thenable p.setup id fn index).bind fun result => .done [.settle cap (.fulfilled (.object result))]
  | (.wrap cap req expected,.fulfilled (.scalar (.text v))) =>
    data fun d => fetch (d.running req) fun _ =>
      demand (v = expected) (.done [.settle cap (.fulfilled (AsyncYieldStar.wrapped req))])
  | (.inner req adapter,.fulfilled (.object id)) => delegateResult p fresh req adapter id
  | (.body req,.fulfilled (.scalar (.text v))) => complete req ⟨v,true⟩
  | (.observer req child,.fulfilled v) => observe p fresh req child v
  | (.finish child paired,r) => finish child paired r
  | _ => .blocked "invalid delegated reaction"

def dispatch (p : AsyncYieldStar.Program) (fresh : Nat) (j : Job) : Code Commands :=
  (handle p fresh j).bind fun ops => data fun after => store after.note (.done ops)

variable {m : System} {p : AsyncYieldStar.Program} {d : Data}

theorem handle_exact (fresh : Nat) (j : Job) :
    Yields m (handle p fresh j) d (AsyncYieldStar.handle p fresh d j) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | finish => exact finish_exact _ _ _
  | observer => cases r <;> first | exact Yields.fail | exact observe_exact _ _ _ _
  | inner =>
    cases r with
    | rejected => exact Yields.fail
    | fulfilled v => cases v <;> first | exact Yields.fail | exact result_exact _ _ _ _
  | resumeReturn =>
    cases r with
    | rejected => exact Yields.fail
    | fulfilled v =>
      cases v with
      | scalar value =>
        dsimp only [handle,AsyncYieldStar.handle]
        apply Yields.data
        apply Yields.fetch
        intro active
        apply Yields.demand
        exact fun _ => delegate_exact _ _ _ _
      | _ => exact Yields.fail
  | assimilate =>
    cases r with
    | rejected => exact Yields.fail
    | fulfilled v =>
      cases v with
      | scalar x =>
        cases x with
        | undef =>
          dsimp only [handle,AsyncYieldStar.handle]
          apply Touches.continueWith (thenable_exact _ _ _ _)
          exact fun _ _ => Yields.done
        | _ => exact Yields.fail
      | _ => exact Yields.fail
  | wrap =>
    cases r with
    | rejected => exact Yields.fail
    | fulfilled v =>
      cases v with
      | scalar x =>
        cases x with
        | text =>
          dsimp only [handle,AsyncYieldStar.handle]
          apply Yields.data
          apply Yields.fetch
          intro active
          apply Yields.demand
          exact fun _ => Yields.done
        | _ => exact Yields.fail
      | _ => exact Yields.fail
  | body =>
    cases r with
    | rejected => exact Yields.fail
    | fulfilled v =>
      cases v with
      | scalar x => cases x <;> first | exact Yields.fail | exact complete_exact _ _
      | _ => exact Yields.fail

theorem dispatch_exact (fresh : Nat) (j : Job) :
    Yields m (dispatch p fresh j) d (AsyncYieldStar.dispatch p fresh d j) := by
  unfold dispatch AsyncYieldStar.dispatch
  apply Yields.bind (handle_exact _ _)
  intro ops after
  apply Yields.data
  exact Yields.store Yields.done

theorem snapshot {fresh : Nat} {j : Job} {q : Tasks} {ops : Commands} {t : World}
    (ran : Runs m (dispatch p fresh j) ⟨d,q⟩ ops t) :
    ∃ u, Runs m (handle p fresh j) ⟨d,q⟩ ops ⟨u,q⟩ ∧
      t.data.logSizes = u.logSizes ++ [u.heap.extra.events.length] := by
  obtain ⟨u,step,saved⟩ := AsyncYieldStar.next_snapshot _ _ _ _
    ((dispatch_exact _ _).mp ran).1
  exact ⟨u,(handle_exact _ _).mpr ⟨step,rfl⟩,congrArg Data.logSizes saved⟩

end JsProof.Test262.AsyncYieldStarComposition
