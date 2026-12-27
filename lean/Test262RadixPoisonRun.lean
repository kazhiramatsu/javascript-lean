import Test262RadixPoison

/-! The result of one callback becomes the input heap of the next.
Throwing and catching leaves the argument in place. The thrown object
is freshly allocated and the harness reads its inherited constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.NumberRadix.Poison
open Objects
open DataViewPrimitive (ResultHeap noGetter constructorKey)

inductive Expect where
  | harness | typeError | rangeError
  deriving Lean.ToExpr, DecidableEq

structure Request where
  target : Target
  expected : Expect
  deriving Lean.ToExpr

abbrev Program := List Request

structure Checked (h : ResultHeap) (q : Request) : Prop where
  lookup : Resolved q.target
  brand : BoxedBrand.ThisValue .number q.target.heap.extra.slots q.target.receiver
    (.number q.target.number)
  abrupt : ∀ k, execute h q.target k = some (thrown h)
  fresh : h.node h.nodes.length = none
  observed : Get noGetter (after h) h.nodes.length constructorKey (.object h.nodes.length) 2
    (.normal (.object error.ctor),after h)
  expected : q.expected = .harness

inductive Run : ResultHeap → Program → ResultHeap → Prop where
  | nil : Run h [] h
  | step : Checked h q → Run (after h) qs u → Run h (q::qs) u

def last : ResultHeap → Program → ResultHeap
  | h,[] => h
  | h,_::xs => last (after h) xs

theorem Run.count (exec : Run h qs u) :
    u.nodes.length = h.nodes.length + qs.length ∧
    u.extra.length = h.extra.length + 3 * qs.length := by
  induction exec with
  | nil => rw [List.length_nil,Nat.mul_zero];exact ⟨rfl,rfl⟩
  | @step h _ qs u _ _ ih =>
    have log := (effects h).2.2.2
    rw [ih.1,ih.2,log,(effects h).2.2.1]
    simp only [List.length_cons,Nat.mul_succ]
    constructor
    · rw [Nat.add_assoc, Nat.add_comm 1]
    · change h.extra.length + 3 + 3 * qs.length = h.extra.length + (3 * qs.length + 3)
      rw [Nat.add_assoc, Nat.add_comm 3]

theorem Run.frame (exec : Run h qs u) (live : h.node i = some o) :
    u.node i = some o := by
  induction exec with
  | nil => exact live
  | step _ _ ih => exact ih (preserve _ live)

def matchesError (q : Request) : Bool := decide (q.expected = .harness)

theorem all_iff (ready : Ready h) (p : Program) :
    p.all matchesError = true ↔ Run h p (last h p) := by
  induction p generalizing h with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true,matchesError,decide_eq_true_eq,ih ready.again]
    constructor
    · rintro ⟨yes,more⟩
      exact .step ⟨resolves _,receiver _,abrupt ready _,(effects h).1,caught ready,yes⟩ more
    · intro ok
      cases ok with
      | step seen rest => exact ⟨seen.expected,rest⟩

def check (p : Program) := !p.isEmpty && p.all matchesError
def Verified (p : Program) : Prop := p.isEmpty = false ∧ Run start p (last start p)

theorem verified : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true',all_iff initial,Verified]

end JsProof.Test262.NumberRadix.Poison
