import Test262ClassicForDeepEffect

/-!
The table and the state machine coincide at every depth.
Every child receives a bound in scope. Every loop executes one
more test than its inclusive count of emitted body visits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open ClassicFor (Execution Final)
open ClassicForLabel (Counter Span Falling scan)
open ForOf (Exit Scalar)
open JsProof.Values (Text)

def finished (bound : Nat) (t : Text) : Final Frame :=
  ⟨.test,.normal (some (.text t)),⟨bound,t⟩⟩

theorem unfold_counter {f rs} (ok : Table f rs) (path : Row) (s : Text) (limit : Nat) :
    (counter f path (limit+1)).run ⟨0,s⟩ =
      ⟨limit+2,finished (limit+1) (s ++ text (board rs path 0 (limit+1)))⟩ := by
  change scan (counter f path (limit+1)) (limit+1) .undef ⟨0,s⟩ = _
  rw [unroll ok,answer,Nat.zero_add]
  rfl

theorem flatten (bs : List Bound) : Table (evaluate bs) (rows bs) := by
  induction bs with
  | nil =>
    intro p s
    rw [rows,text,text,List.append_nil,evaluate]
  | cons b bs ih =>
    intro p s
    rw [evaluate,rows,width]
    dsimp only
    rw [unfold_counter ih]
    rfl

/-- The algorithm visits exactly the allowed row choices, including
all invocations of the inner statements. Outer indices are immutable
in each invocation. Each child can start with any accumulated text. -/
def Nested : List Bound → Row → Prop
  | [],path => ∀ t, evaluate [] path t = appended (t ++ line path)
  | b::bs,path =>
    ∃ limit, b.read path = some limit ∧ limit ≤ 1 ∧
      (∀ t, let c := counter (evaluate bs) path (limit+1)
            Execution c.machine [] (limit+2) ⟨0,t⟩
              (finished (limit+1) (t ++ text (rows (b::bs) path)))) ∧
      ∀ i, i ≤ limit → Nested bs (path ++ [i])

theorem nested {bs path} (small : Binary path) (ok : available path.length bs = true) :
    Nested bs path := by
  induction bs generalizing path with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    rw [available,Bool.and_eq_true] at ok
    obtain ⟨n,read,le⟩ := read_inside small ok.1
    refine ⟨n,read,le,?_,?_⟩
    · intro t
      have ran := ClassicForLabel.execution (falls (evaluate bs) path (n+1)) ⟨0,t⟩
      rw [unfold_counter (flatten bs)] at ran
      dsimp only
      rw [rows,width,read]
      exact ran
    · intro i h
      apply ih (child_binary small (Nat.le_trans h le))
      rw [List.length_append]
      exact ok.2

theorem line_digits {path : Row} (small : Binary path) :
    line path = (path.flatMap fun x => GeneratorMeta.ascii (toString x)) ++ [10] := by
  induction path with
  | nil => rfl
  | cons i is ih =>
    have ok := small _ (.head _)
    have tail : Binary is := fun x mem => small x (.tail _ mem)
    rw [line,List.flatMap_cons,ih tail]
    cases i with
    | zero => rfl
    | succ n =>
      have zero := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ok)
      subst n
      rfl

end JsProof.Test262.ClassicForDeep
