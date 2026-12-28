import Test262TryForInVisit

/-!
Equivalence with direct cursor execution on all finite static walks, including early exit. Determinism, the initial-segment property and preservation of any monotone observation follow independently of the implementation's enumeration budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Cursor Step Walk still)
open GeneratorMeta (unpack repack)

variable {S H V : Type}
variable {h : Heap H} {b : Body S V} {c : Cursor} {v : V} {s : S} {out : Result S V}
  {xs : List Text}

theorem same_step {p q} (a : Step h c p) (b : Step h c q) : p = q :=
  Option.some.inj (a.run.symm.trans b.run)

theorem Visit.complete {t : Heap H} (ok : Visit h b c v s out) (full : Walk still h c xs t) :
    TryForIn.complete b xs v s = some out := by
  induction full generalizing v s out with
  | done stop =>
    cases ok with
    | done => rfl
    | skip first _ | exit first _ _ | more first _ _ _ => cases same_step stop first
  | skip step _ ih =>
    cases ok with
    | done first | exit first _ _ | more first _ _ _ => cases same_step step first
    | skip first rest => cases same_step step first;exact ih rest
  | emit step noop _ ih =>
    cases noop
    cases ok with
    | done first | skip first _ => cases same_step step first
    | exit first body ends =>
      cases same_step step first
      rw [TryForIn.complete]
      refine repack body ?_
      dsimp only
      rw [ends];rfl
    | more first body again rest =>
      cases same_step step first
      rw [TryForIn.complete]
      refine repack body ?_
      dsimp only
      rw [again]
      exact repack (ih rest) rfl

theorem visit_iff {t : Heap H} (full : Walk still h c xs t) :
    complete b xs v s = some out ↔ Visit h b c v s out :=
  ⟨from_walk full,fun ok => ok.complete full⟩

theorem Visit.deterministic {t : Heap H} {other} (full : Walk still h c xs t)
    (one : Visit h b c v s out) (two : Visit h b c v s other) : out = other :=
  Option.some.inj ((one.complete full).symm.trans (two.complete full))

theorem Visit.initial_segment {t : Heap H} (full : Walk still h c xs t)
    (ok : Visit h b c v s out) : ∃ rest, xs = out.keys ++ rest :=
  prefix_keys (ok.complete full)

theorem Visit.preserve {P : S → Nat}
    (step : ∀ k s r, b k s = some r → P s ≤ P r.2)
    (ok : Visit h b c v s out) : P s ≤ P out.outcome.2 := by
  induction ok with
  | done => exact Nat.le_refl _
  | skip _ _ ih => exact ih
  | exit _ body _ => have ended := step _ _ _ body;exact ended
  | more _ body _ _ ih => exact Nat.le_trans (step _ _ _ body) ih

end JsProof.Test262.TryForIn
