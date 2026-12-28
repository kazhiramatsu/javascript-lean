import Test262AnnexForInExact

/-!
Every trial has a fresh local frame. All source assertions compare finite Number values and distinguish negative zero. Each subsequent call begins only after the preceding call has completed with every assertion successful.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexForIn
open GeneratorMeta (num unpack repack)

inductive Slot where
  | current | effects | stored | iterations
  deriving Lean.ToExpr

structure Probe where
  slot : Slot
  neg : Bool
  expected : Nat
  deriving Lean.ToExpr

def read (s : Locals) : Slot → V
  | .current => s.current
  | .stored => s.stored
  | .effects => num s.effects
  | .iterations => num s.iterations

def holds (s : Locals) (q : Probe) : Prop :=
  read s q.slot = (if q.neg then negative q.expected else num q.expected)

def asserting (s : Locals) : List Probe → Bool
  | [] => true
  | q::qs => decide (read s q.slot = (if q.neg then negative q.expected else num q.expected)) &&
      asserting s qs

theorem asserting_iff {s qs} :
    asserting s qs = true ↔ ∀ q ∈ qs, holds s q := by
  induction qs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons q qs ih =>
    rw [asserting,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩ x mem
      cases mem with
      | head => exact head
      | tail _ h => exact tail _ h
    · exact fun all => ⟨all _ (.head _),fun _ h => all _ (.tail _ h)⟩

structure Trial where
  form : Form
  probes : List Probe
  deriving Lean.ToExpr

abbrev Program := List Trial

def test (p : Trial) : Bool :=
  match enumerate p.form with
  | some (_,t) => asserting t.extra p.probes
  | none => false

def Passed (p : Trial) : Prop :=
  ∃ ks t, Result p.form ks t ∧ ∀ q ∈ p.probes, holds t.extra q

theorem test_iff {p} : test p = true ↔ Passed p := by
  constructor
  · intro ok
    rw [test,covered] at ok
    exact ⟨_,_,exact_result _,asserting_iff.mp ok⟩
  · rintro ⟨ks,t,r,a⟩
    rw [test,result_iff.mpr r]
    exact asserting_iff.mpr a

def check : Program → Bool
  | [] => true
  | x::xs => test x && check xs

inductive Observed : Program → Prop where
  | nil : Observed []
  | cons : Passed x → Observed xs → Observed (x::xs)

theorem check_iff {p} : check p = true ↔ Observed p := by
  induction p with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [check,Bool.and_eq_true,test_iff,ih]
    constructor
    · exact fun ⟨a,b⟩ => .cons a b
    · intro ok
      cases ok with
      | cons a b => exact ⟨a,b⟩

end JsProof.Test262.AnnexForIn
