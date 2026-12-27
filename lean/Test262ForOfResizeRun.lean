import Test262ForOfResizeTrace

/-!
The physical visits determine both normal exhaustion and abrupt
protocol failure. The output retains all values preceding a TypeError.
The iteration counter is exact, including one final iterator pull.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

def Finished (p : Scenario) (e : Element) (r : Final State) : Prop :=
  r.state.changed = p.request.isSome ∧
  ((∃ xs n v, p.expected = some xs ∧ r.state.values = xs ∧
    r.why = .exhausted ∧ r.exit = .normal (some v) ∧
    r.state.bound p e = some n ∧ n ≤ r.state.index) ∨
   (p.expected = none ∧ r.state.changed = true ∧
    r.why = .protocol .typeError ∧ r.exit = .raised .typeError ∧
    (p.record e r.state.bytes).outOfBounds = true))

variable {p : Scenario} {e : Element} {s : State} {v : Scalar} {r : Final State}
  {little : Bool} {h k : Bytes}

theorem terminal (last : Last (engine p e) [] v s r)
    (ok : accepted p r = true) : r.state = s ∧ Finished p e r := by
  rw [accepted,Bool.and_eq_true] at ok
  obtain ⟨hit,answer⟩ := ok
  have changed := of_decide_eq_true hit
  rw [Last] at last
  cases wanted : p.expected with
  | some xs =>
    rw [wanted] at answer
    cases why : r.why <;> rw [why] at answer <;> try cases answer
    rw [why] at last
    obtain ⟨stopped,returned⟩ := last
    obtain ⟨n,seen,bound,eq⟩ := exhausted stopped
    subst s
    exact ⟨rfl,changed,.inl ⟨xs,n,v,wanted,of_decide_eq_true answer,why,returned,seen,bound⟩⟩
  | none =>
    rw [wanted] at answer
    cases why : r.why with
    | exhausted | closed => rw [why] at answer; cases answer
    | protocol error =>
      cases error <;> rw [why] at answer <;> try cases answer
      rw [why] at last
      obtain ⟨caught,raised⟩ := last
      obtain ⟨out,eq⟩ := invalid caught
      subst s
      exact ⟨rfl,changed,.inr ⟨wanted,answer,why,raised,out⟩⟩

def Measured (p : Scenario) (e : Element) (r : Final State) (n : Nat) : Prop :=
  (p.record e (10*e.bytes)).outOfBounds = false ∧
  n + 1 ≤ 21 ∧ Execution (engine p e) [] (n+1) .undef (start e) r ∧
  Finished p e r ∧ r.state.index = n ∧ r.state.values.length = n ∧
  ∀ little h k, Seed e little 10 h k → ∃ b,
    Visits p e little n (start e) (initial e k) r.state b ∧
    Ready e little r.state b ∧
    (if p.request.isSome then
      Objects.Resizable.Resize 0 (initial e k) (p.after e) true (true,b)
     else b = initial e k)

theorem measured (ran : evaluate p e = some r) (ok : accepted p r = true) :
    ∃ n, Measured p e r n := by
  rw [evaluate] at ran
  cases safe : valid p e with
  | false => rw [safe] at ran; cases ran
  | true =>
    rw [safe] at ran
    rw [valid,Bool.and_eq_true] at safe
    have inBounds : (p.record e (10*e.bytes)).outOfBounds = false := by
      simpa only [Bool.not_eq_true'] using safe.1
    have allowed := of_decide_eq_true safe.2
    obtain ⟨n,le,exec⟩ := sound ran
    obtain ⟨i,w,s,eq,pre,last⟩ := exec.effects
    obtain ⟨same,done⟩ := terminal last ok
    subst s
    subst n
    have runs : ∀ little h k, Seed e little 10 h k → ∃ b,
        Visits p e little i (start e) (initial e k) r.state b ∧ Ready e little r.state b :=
      fun _ _ _ seed => simulate pre ⟨rfl,rfl,fun _ => rfl,seeded seed⟩ allowed
    obtain ⟨k,seed⟩ := fill e false (n := 10) (Nat.le_refl _) Objects.DataViews.zeros
    obtain ⟨_,trace,_⟩ := runs _ _ _ seed
    refine ⟨i,inBounds,le,exec,done,trace.count.1.trans (Nat.zero_add _),
      trace.count.2.trans (Nat.zero_add _),?_⟩
    intro little h k seed
    obtain ⟨b,visits,ready⟩ := runs _ _ _ seed
    refine ⟨b,visits,ready,?_⟩
    have action := visits.effect
    rw [done.1] at action
    change (if false = p.request.isSome then _ else _) at action
    cases status : p.request.isSome with
    | false => rw [status,ite_eq_left rfl] at action; exact action
    | true =>
      rw [status,ite_eq_right (by decide : false ≠ true)] at action
      exact action.2.2

end JsProof.Test262.ForOf.Resize
