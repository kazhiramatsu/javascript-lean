import Test262AsyncInterleavedReceipt

/-!
Only a completely drained execution can pass. Observe the one
comparison at the time of the assertion, its stable final array, the
argument list of the direct $DONE reaction, all native settlements and
the absence of missed rejections. The single decimal digit requirement
bounds the syntax client, independently of the generic queue law.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
def budget : Flavor → Nat
  | .pair => 5
  | .generator => 6
  | .walk 0 => 2
  | .walk (n+1) => (n+1)*8

def applicable : Flavor → Bool
  | .walk n => decide (n ≤ 4)
  | _ => true

def initialOK (g : Flavor) (s : World) : Bool :=
  decide (s.data.actual = first g) &&
  match g with
  | .walk n => decide (visible s.tasks.queue = front n)
  | _ => true

def tags (js : List Job) := js.map Prod.fst

def ordered (g : Flavor) (js : List Job) : Bool :=
  match g with
  | .pair => decide (tags js = [.first,.second,.afterSecond,.compare,.report 5])
  | .generator => decide (tags js = [.first,.second,.afterSecond,.compare,.returned,.report 5])
  | .walk _ => true

def settled (w : Tasks) (i : Nat) : Bool :=
  match w.lookup i with
  | some (.settled _) => true
  | _ => false

def allSettled (w : Tasks) : Nat → Bool
  | 0 => true
  | n+1 => settled w n && allSettled w n

theorem settled_iff (w : Tasks) (n : Nat) :
    allSettled w n = true ↔ ∀ i, i < n → ∃ q, w.lookup i = some (.settled q) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ bad => False.elim (Nat.not_lt_zero _ bad),fun _ => rfl⟩
  | succ n ih =>
    rw [allSettled,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨this,earlier⟩ i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | lt
      · subst i
        rw [settled] at this
        cases seen : w.lookup n with
        | none => rw [seen] at this; cases this
        | some x =>
          cases x with
          | pending => rw [seen] at this; cases this
          | settled q => exact ⟨q,rfl⟩
      · exact earlier _ lt
    · intro done
      obtain ⟨q,eq⟩ := done _ (Nat.lt_succ_self _)
      refine ⟨?_,fun i lt => done _ (Nat.lt_succ_of_lt lt)⟩
      rw [settled,eq]

def finalOK (p : Program) (t : World) :=
  decide (t.data.status = .done) && decide (t.data.actual = p.expected) &&
  decide (t.data.checked = [p.expected]) && decide (t.data.reports = [[.scalar .undef]]) &&
  decide (t.tasks.unhandled = []) && allSettled t.tasks t.tasks.fresh

def evaluate (p : Program) : Option (World × List Job × World) := do
  let s ← launch p
  let (js,t) ← receipt (instrumented p) (budget p.flavor) s
  pure (s,js,t)

def accept (p : Program) (s : World) (js : List Job) (t : World) :=
  applicable p.flavor && initialOK p.flavor s && ordered p.flavor js &&
    decide (js.length = budget p.flavor) && finalOK p t

def check (p : Program) :=
  match evaluate p with
  | some (s,js,t) => accept p s js t
  | none => false

def Execution (p : Program) (s : World) (js : List Job) (t : World) :=
  launch p = some s ∧ Reactions.Runs (instrumented p) s js t ∧ accept p s js t = true

theorem details {p s js t} (ok : Execution p s js t) :
    initialOK p.flavor s = true ∧ ordered p.flavor js = true ∧
      js.length = budget p.flavor ∧ finalOK p t = true := by
  have hs := ok.2.2
  rw [accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1.2,hs.1.1.2,of_decide_eq_true hs.1.2,hs.2⟩

end JsProof.Test262.Interleaved
