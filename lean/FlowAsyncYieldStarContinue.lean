import FlowAsyncYieldStarSubmit

/-! A non-final delegate reply suspends the generator again. Completing
    a return bypasses the rest of the generator body. Other final
    replies evaluate its tail and wait for the explicit output. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)

open AsyncYieldStar (wrapped result awaited)

def complete (req : Nat) (reply : Reply) : Code Commands :=
  data fun d => fetch (d.running req) fun a =>
    let phase := if reply.done then AsyncYieldStar.Phase.completed else .suspended
    store {d with
      phase
      active := some {a with received := some reply}
      replies := d.replies ++ [reply]} <|
      .done [.settle req (.fulfilled (result req))]

def completeInner (p : AsyncYieldStar.Program) (fresh req : Nat) (reply : Reply) : Code Commands :=
  data fun d => fetch (d.running req) fun a =>
    if !reply.done || a.round.request.method == .leave then complete req reply
    else match p.body.tail with
      | none => .blocked "missing delegation tail"
      | some (label,out) =>
        store {d with heap := AsyncYieldStar.emit d.heap (.result label reply.value)}
          (.done (awaited fresh (.text out) (.body req)))

def delegateResult (p : AsyncYieldStar.Program) (fresh req : Nat)
    (adapter : Option Reply) (id : Nat) : Code Commands :=
  data fun d => match adapter with
    | some reply =>
      demand ((!d.binding.asyncMode && Async.Value.object id == wrapped req) = true)
        (completeInner p fresh req reply)
    | none =>
      demand (d.binding.asyncMode = true) <|
        (inspect p.setup id).bind (completeInner p fresh req)

variable {m : System} {d : Data} {p : AsyncYieldStar.Program}

theorem complete_exact (req : Nat) (reply : Reply) :
    Yields m (complete req reply) d (AsyncYieldStar.complete d req reply) := by
  apply Yields.data
  unfold AsyncYieldStar.complete
  apply Yields.fetch
  exact fun _ => Yields.store Yields.done

theorem inner_exact (fresh req : Nat) (reply : Reply) :
    Yields m (completeInner p fresh req reply) d
      (AsyncYieldStar.completeInner p d fresh req reply) := by
  apply Yields.data
  unfold AsyncYieldStar.completeInner
  apply Yields.fetch
  intro a
  cases (!reply.done || a.round.request.method == .leave)
  · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    cases p.body.tail with
    | none => exact Yields.fail
    | some pair => obtain ⟨_,_⟩ := pair; exact Yields.store Yields.done
  · rw [ite_eq_left rfl,ite_eq_left rfl]
    exact complete_exact _ _

theorem result_exact (fresh req : Nat) (adapter : Option Reply) (id : Nat) :
    Yields m (delegateResult p fresh req adapter id) d
      (AsyncYieldStar.delegateResult p d fresh req adapter id) := by
  apply Yields.data
  unfold AsyncYieldStar.delegateResult
  cases adapter with
  | some reply =>
    apply Yields.demand
    exact fun _ => inner_exact _ _ _
  | none =>
    apply Yields.demand
    intro asyncMode
    apply Touches.continueWith (inspect_exact _ _)
    exact fun _ _ => inner_exact _ _ _

end JsProof.Test262.AsyncYieldStarComposition
