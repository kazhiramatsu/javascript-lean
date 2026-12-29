import ObjectJSONReviverLaws

/-! ECMA-262 (2026) §25.5.2.4 passes a fresh context as the third
argument. When callbacks ignore arity, context and its identity, that
private allocation can be projected out. The result then agrees with
the 2025 two-argument call for any original parse records. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

variable {S : Type} {ops : Ops S}

theorem independent_run (free : Independent ops) (fuel : Nat) (left right : Edition)
    (h : Heap S) (i : ObjectId) (key : Text) :
    run ops fuel left h i key = run ops fuel right h i key := by
  have both := trace_refines ops (Nat.le_refl fuel)
  cases x : run ops fuel left h i key with
  | some out =>
    exact (run_iff.mpr (both _ _ (.inr free) _ _ _ _ (run_iff.mp x))).symm
  | none =>
    cases y : run ops fuel right h i key with
    | none => rfl
    | some out =>
      have yes := run_iff.mpr (both _ left (.inr free) _ _ _ _ (run_iff.mp y))
      rw [x] at yes
      cases yes

theorem edition_projection (free : Independent ops) (n : Nat) (table : Records)
    (source : Option Record) (proto : ObjectId) (h : Heap S) (v : Value) :
    start ops n (.es2026 table source) proto h v = start ops n .es2025 proto h v :=
  independent_run free _ _ _ _ _ _

def Both (ops : Ops S) (n : Nat) (proto : ObjectId) (h : Heap S) (v : Value)
    (out : Outcome S Value) :=
  (∀ table source, Starts ops n (.es2026 table source) proto h v out) ∧
    Starts ops n .es2025 proto h v out

theorem both_iff (free : Independent ops) {n proto h v out} :
    start ops n .es2025 proto h v = some out ↔ Both ops n proto h v out := by
  constructor
  · intro ran
    exact ⟨fun table source => start_iff.mp
      ((edition_projection free n table source proto h v).trans ran),start_iff.mp ran⟩
  · exact fun trace => start_iff.mpr trace.2

theorem eventual {n ed proto h v out} (trace : Starts ops n ed proto h v out) :
    ∀ m, n ≤ m → start ops m ed proto h v = some out := by
  intro m more
  exact run_iff.mpr (Trace.weaken trace more)

theorem result_unique {n m ed proto h v x y}
    (a : Starts ops n ed proto h v x) (b : Starts ops m ed proto h v y) : x = y :=
  deterministic a b

end JsProof.Objects.Reviver
