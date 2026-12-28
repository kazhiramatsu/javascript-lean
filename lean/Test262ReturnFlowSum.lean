import Test262ReturnFlowCall
import Test262JumpSumProgram

/-!
The summation uses the same checked arithmetic as the break loop. Prove equivalence of their bodies up to the change from break to a return of undefined. At the loop boundary that return must propagate to the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (V flag strict num truth)
open JumpSum (State sums triangle)
open TryLoop (Step Trace)
open BlockAbrupt (follow)

def branch (m : Nat) : TryFlow.Action State V :=
  TryFlow.condition .undef truth
    (fun s => some (.ok (flag (strict (num s.i) (num (m+1)))),s))
    (leave .undef) TryFlow.empty

def add : TryFlow.Action State V := fun s =>
  let total := s.sum+s.i
  if total ≤ 2^53 then some (.normal (some (num total)),{s with sum := total})
  else none

def sumBody (m : Nat) := follow (branch m) add

def machine (limit m : Nat) : TryLoop.Loop State V :=
  {JumpSum.machine limit (.stopAfter m) with body := sumBody m}

def transfer : TryFlow.Outcome State V → TryFlow.Outcome State V
  | (.stop none _,t) => (.returned .undef,t)
  | r => r

theorem transfer_body (m : Nat) (s : State) :
    sumBody m s = (JumpSum.body (.stopAfter m) s).map transfer := by
  have pick (yes : Bool) (eq : strict (num s.i) (num (m+1)) = yes) :
      branch m s = some (if yes then .returned .undef else .normal (some .undef),s) ∧
      JumpSum.action (.stopAfter m) s =
        some (if yes then .stop none (some .undef) else .normal (some .undef),s) := by
    unfold branch
    rw [JumpSum.action]
    cases yes with
    | true =>
      have hit :
          (fun t : State => some ((Except.ok (flag (strict (num t.i) (num (m+1)))) :
            Except V V),t)) s = some (.ok (flag true),s) := by dsimp only;rw [eq]
      exact ⟨TryFlow.condition_iff.mpr (.left (result := (.returned Objects.Value.undef,s)) hit rfl rfl),
        TryFlow.condition_iff.mpr (.left (result := (.stop none none,s)) hit rfl rfl)⟩
    | false =>
      have miss :
          (fun t : State => some ((Except.ok (flag (strict (num t.i) (num (m+1)))) :
            Except V V),t)) s = some (.ok (flag false),s) := by dsimp only;rw [eq]
      exact ⟨TryFlow.no_else miss rfl,TryFlow.no_else miss rfl⟩
  cases eq : strict (num s.i) (num (m+1)) with
  | true =>
    obtain ⟨a,b⟩ := pick true eq
    rw [sumBody,follow,a,JumpSum.body,b];rfl
  | false =>
    obtain ⟨a,b⟩ := pick false eq
    rw [sumBody,follow,a,JumpSum.body,b]
    change (add s >>= fun out => some (BlockAbrupt.fill (some .undef) out.1,out.2)) =
      (add s).map transfer
    unfold add
    dsimp only
    split <;> rfl

theorem prior {m limit} (terms : m+1 ≤ limit) (short : limit ≤ 2^53) (fits : triangle m ≤ 2^53)
    (distance k : Nat) (atStop : k+distance = m) (previous : V) :
    Trace (machine limit m) (distance+1) true previous (sums k) (.returned .undef,sums m) := by
  have stopSafe := Nat.le_trans terms short
  induction distance generalizing k previous with
  | zero =>
    cases (show k = m from atStop)
    have hit : (machine limit m).condition true (sums m) = some true :=
      JumpSum.enter (s := sums m) terms short
    have endNow : sumBody m (sums m) = some (.returned .undef,sums m) := by
      rw [transfer_body,JumpSum.stop_effect stopSafe];rfl
    exact .done (.exit hit endNow rfl)
  | succ d ih =>
    have early : k < m := by rw [← atStop];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : k+1+d = m := by rw [Nat.add_assoc,Nat.add_comm 1 d];exact atStop
    have range : k+1 ≤ limit := Nat.le_trans early (Nat.le_trans (Nat.le_succ _) terms)
    have ok : k+1+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ early) stopSafe
    have step : sumBody m (sums k) =
        some (.normal (some (num (triangle (k+1)))),⟨k+1,triangle (k+1)⟩) := by
      rw [transfer_body,JumpSum.before_break early stopSafe fits];rfl
    have hit : Step (machine limit m) true previous (sums k)
        (.more (num (triangle (k+1))) (sums (k+1))) :=
      .more (JumpSum.enter (s := sums k) range short) step rfl
        (JumpSum.advanced (mode := .stopAfter m) (limit := limit) ok)
    exact .more hit (ih _ next _)

end JsProof.Test262.ReturnFlow
