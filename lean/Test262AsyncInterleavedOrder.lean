import Test262AsyncInterleavedTransfer

/-!
Refine full histories to a second FIFO that retains only jobs
relevant to the observable interleaving. Even a silent adoption job
must preserve both the projected queue and the current observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
variable {p : Program} {s t : World} {j : Job} {js : List Job} {n : Nat}

theorem transition (walk : p.flavor = .walk n)
    (queue : s.tasks.queue = j::js)
    (run : handle p (AsyncEdge.pop s) j = some t) :
    visible t.tasks.queue = visible js ++ added j ∧
      t.data.actual = s.data.actual ++ writes j := by
  have yes := (handled run).2
  rw [monitor,walk] at yes
  change valid (AsyncEdge.pop s) j t = true at yes
  rw [valid,Bool.and_eq_true] at yes
  have q := of_decide_eq_true yes.1
  change visible t.tasks.queue = visible s.tasks.queue.tail ++ added j at q
  rw [queue] at q
  exact ⟨q,of_decide_eq_true yes.2⟩

theorem simulation (walk : p.flavor = .walk n)
    (run : Reactions.Runs (instrumented p) s js t) :
    Reactions.Runs active (visible s.tasks.queue) (visible js) [] ∧
    t.data.actual = s.data.actual ++ traces (visible js) := by
  induction run with
  | @idle s empty =>
    change s.tasks.queue = [] at empty
    rw [empty]
    exact ⟨.idle rfl,(List.append_nil _).symm⟩
  | @next s t out j queue log nonempty tick _ ih =>
    obtain ⟨later,emission⟩ := transition walk nonempty tick
    obtain ⟨projected,actual⟩ := ih
    change s.tasks.queue = j::queue at nonempty
    rw [later] at projected
    rw [nonempty,visible,visible,actual,emission,List.append_assoc]
    cases event : exposed j with
    | none =>
      rw [added,event] at projected
      dsimp only at projected
      rw [List.append_nil] at projected
      rw [writes,event]
      exact ⟨projected,rfl⟩
    | some x =>
      rw [added,event] at projected
      rw [writes,event]
      exact ⟨.next (js := visible queue) (t := visible queue ++ generated x)
        rfl rfl projected,rfl⟩

theorem order (walk : p.flavor = .walk n)
    (shape : visible s.tasks.queue = front n)
    (firstLog : s.data.actual = [promised (n*2)])
    (run : Reactions.Runs (instrumented p) s js t) :
    visible js = schedule n ∧
    t.data.actual = promised (n*2) :: traces (schedule n) := by
  obtain ⟨seen,output⟩ := simulation walk run
  rw [shape] at seen
  have eq := (seen.deterministic (cycle n)).1
  rw [eq,firstLog] at output
  exact ⟨eq,output⟩

theorem observations (n : Nat) :
    traces (schedule (n+1)) =
      promised (n*2+1) :: awaited (n+1) :: promised (n*2) :: traces (schedule n) := rfl

end JsProof.Test262.Interleaved
