import ObjectJSONReviverMachine

/-! Preserve a trace when increasing its depth allowance or changing
between callback signatures on which the implementation is independent.
Heap and abrupt outcomes must agree exactly, at every recursive step. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

variable {S A B : Type}

def Independent (ops : Ops S) : Prop :=
  ∀ h i k v context, ops.call h i k v context = ops.call h i k v none

def Compatible (ops : Ops S) (left right : Edition) :=
  left = right ∨ Independent ops

theorem Compatible.below {ops : Ops S} {left right} (rel : Compatible ops left right)
    (v : Value) (k : Text) : Compatible ops (left.descend v k) (right.descend v k) :=
  rel.imp (congrArg (Edition.descend v k)) id

theorem Compatible.agree {ops : Ops S} {left right} (rel : Compatible ops left right)
    (h : Heap S) (i : ObjectId) (k : Text) (v : Value) :
    ops.call h i k v (left.context v) = ops.call h i k v (right.context v) := by
  rcases rel with rfl|free
  · rfl
  · exact (free _ _ _ _ _).trans (free _ _ _ _ _).symm

theorem Through.lift {p q : Rule S A} {a b : A → Heap S → Rule S B} {out}
    (proof : Through p a out) (first : ∀ result, p result → q result)
    (next : ∀ x t result, a x t result → b x t result) : Through q b out := by
  cases proof with
  | error h => exact .error (first _ h)
  | throw h => exact .throw (first _ h)
  | normal h continue_ => exact .normal (first _ h) (next _ _ _ continue_)

def Refines (ops : Ops S) (a b : Visit S) :=
  ∀ left right, Compatible ops left right →
    ∀ h i k out, a left h i k out → b right h i k out

theorem each_refines {ops : Ops S} {a b : Visit S}
    (child : Refines ops a b) {left right : Text → Edition}
    (same : ∀ k, Compatible ops (left k) (right k)) (i : ObjectId) (xs : List Text)
    (h : Heap S) (out : Outcome S Unit) (trace : Each ops a left i xs h out) :
    Each ops b right i xs h out := by
  induction xs generalizing h out with
  | nil => exact trace
  | cons k ks ih =>
    rw [Each] at trace ⊢
    apply trace.lift (child _ _ (same k) _ _ _)
    intro v t step more
    exact more.lift (fun _ => id) (fun _ => ih)

theorem descend_refines {ops : Ops S} {a b : Visit S} (child : Refines ops a b)
    {left right} (same : Compatible ops left right) (v : Value) (s : Heap S)
    (out : Outcome S Unit) (proof : Descend ops a left v s out) :
    Descend ops b right v s out := by
  cases v with
  | primitive | symbol => exact proof
  | object i =>
    rw [Descend] at proof ⊢
    exact proof.lift (fun _ => id) (each_refines child (same.below _) i)

theorem trace_refines (ops : Ops S) {n m : Nat} (more : n ≤ m) :
    Refines ops (Trace ops n) (Trace ops m) := by
  induction n generalizing m with
  | zero => exact fun _ _ _ _ _ _ _ impossible => False.elim impossible
  | succ n ih =>
    cases m with
    | zero => cases more
    | succ m =>
      intro left right same h i k out trace
      rw [Trace] at trace ⊢
      apply trace.lift (fun _ => id)
      intro v t result tail
      apply tail.lift (descend_refines (ih (Nat.le_of_succ_le_succ more)) same _ _)
      intro _ u final called
      rw [← same.agree]
      exact called

theorem Trace.weaken {ops : Ops S} {n m ed h i k out} (proof : Trace ops n ed h i k out)
    (more : n ≤ m) : Trace ops m ed h i k out :=
  trace_refines ops more _ _ (.inl rfl) _ _ _ _ proof

theorem deterministic {ops : Ops S} {n m ed h i k a b} (x : Trace ops n ed h i k a)
    (y : Trace ops m ed h i k b) : a = b := by
  rcases Nat.le_total n m with le|le
  · exact Option.some.inj ((run_iff.mpr (x.weaken le)).symm.trans (run_iff.mpr y))
  · exact Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr (y.weaken le)))

end JsProof.Objects.Reviver
