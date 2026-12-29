import Test262NumericUnitsCount

/-!
Each entering state is the previous exit. Successful probes preserve the failure bookkeeping and have exact counter increments. A false final condition produces undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open NumericPrefix (Call Policy)
open NumericText (Digits digit scan power)
open NumericSpaces (Steps)

def request (op : Kind) (u : Nat) : Call :=
  match op with
  | .floating => floating u
  | .integer => (integer u).call

def target : Kind → Number
  | .floating => .ofNat 1
  | .integer => .ofNat 71

def Observe (op : Kind) (p : Policy) (u : Nat) :=
  StringUnits.Invoke (.code u) [u] ∧ (request op u).Effect p (target op) ∧
    (target op).strictEqual (target op) = true

theorem observe (small : u < 65536) (hit : tests op u = true) (exact : Assumes op p) :
    Observe op p u := by
  refine ⟨code small,?_,?_⟩
  · cases op with
    | floating => exact floating_call small hit p
    | integer => exact integer_call small hit exact
  · cases op with
    | floating => exact (Number.strictEqual_self _).mpr (Number.natural_not_nan 1)
    | integer => exact (Number.strictEqual_self _).mpr (Number.natural_not_nan 71)

structure State where
  index : Nat
  count : Nat
  errors : Nat
  first : Nat
  last : Option Nat
  hexO : Option Text
  hexP : Option Text
  deriving Repr,DecidableEq,Lean.ToExpr

def state (op : Kind) (i : Nat) : State := ⟨i,count op i,0,0,none,none,none⟩

inductive Step (op : Kind) (p : Policy) : State → State → Prop where
  | skip (test : tests op h.index = false) :
      Step op p h {h with index := h.index+1}
  | probe (test : tests op h.index = true) (read : Observe op p h.index)
      (next : (Number.ofNat (h.count+1)).finiteUnits = some (false,(h.count+1)*2^1074)) :
      Step op p h {h with index := h.index+1, count := h.count+1}

theorem advance (exact : Assumes op p) (small : u < 65536) :
    Step op p (state op u) (state op (u+1)) := by
  rw [state,state,update,delta]
  cases hit : tests op u with
  | false => exact .skip hit
  | true =>
    have le : count op u + 1 ≤ 2^53 :=
      Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (bound op u)) small) (by decide)
    exact .probe hit (observe small hit exact) (Number.natural_exact le)

theorem Step.unique (a : Step op p s t) (b : Step op p s u) : t = u := by
  cases a with
  | skip x =>
    cases b with
    | skip => rfl
    | probe y => cases x.symm.trans y
  | probe x =>
    cases b with
    | skip y => cases x.symm.trans y
    | probe => rfl

def Executes (op : Kind) (p : Policy) (out : State) (value : Datum) :=
  state op 0 = ⟨0,0,0,0,none,none,none⟩ ∧
  Steps (fun u => Step op p (state op u) (state op (u+1))) 65536 0 ∧
  out = state op 65536 ∧ (Number.ofNat out.errors).gt .posZero = false ∧ value = .undef

theorem run (exact : Assumes op p) :
    Executes op p out value ↔ out = state op 65536 ∧ value = .undef := by
  refine ⟨fun ok => ⟨ok.2.2.1,ok.2.2.2.2⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,Steps.complete _ 0 65536 (by decide) (fun _ _ hi => advance exact hi),rfl,rfl,rfl⟩

theorem conditional (ok : Executes .integer NumericPrefix.reject out value) : False := by
  have atZero := ok.2.1.bounds.2 0 (by decide) (by decide)
  cases atZero with
  | probe _ obs =>
    have read := Call.eval_iff.mpr obs.2.1
    cases (rejected (u:=0) (by decide) rfl).symm.trans read

end JsProof.Test262.NumericUnits
