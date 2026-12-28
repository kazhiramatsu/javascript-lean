import Test262DateMutationRead

/-!
Interpret the optional initial update and the replacement expression
in their own positions. Compare the return value and the final slot
separately. Every getter observation is read from the final world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateMutation
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready Read Wrote)
open DateRealm (Holds)
open GeneratorMeta (unpack guarded)

def Replacement.eval : Replacement → Option Epoch
  | .nan => some .invalid
  | .millis e => (e.eval []).map Epoch.finite

inductive Replaced : Replacement → Epoch → Prop where
  | nan : Replaced .nan .invalid
  | expr : DateExpr.Evaluated [] e n → Replaced (.millis e) (.finite n)

theorem replaced {x v} (h : Replacement.eval x = some v) : Replaced x v := by
  cases x with
  | nan => cases h; exact .nan
  | millis e =>
    cases ok : e.eval [] with
    | none => rw [Replacement.eval,ok] at h; cases h
    | some n => rw [Replacement.eval,ok] at h; cases h; exact .expr (DateExpr.evaluated ok)

def initial (e : Epoch) : Option Setup → Option Epoch
  | none => some e
  | some s => (numericEdit s.method e s.values).map (Edit.slot e)

inductive Started (r : Table) (w : World Nat) (i : ObjectId) :
    Option Setup → World Nat → Prop where
  | skip : Started r w i none w
  | call {s : Setup} : Wrote r s.method w i s.values out t → Started r w i (some s) t

variable {r : Table} {w : World Nat} {i : ObjectId} {e out : Epoch}

theorem started (pre : Ready r w) (obj : Holds r.realm w i e) {setup x}
    (ok : initial e setup = some x) :
    ∃ t, Started r w i setup t ∧ t.heap = w.heap ∧ Ready r t ∧ Holds r.realm t i x := by
  cases setup with
  | none => cases ok; exact ⟨_,.skip,rfl,pre,obj⟩
  | some s =>
    cases a : numericEdit s.method e s.values with
    | none => rw [initial,a] at ok; cases ok
    | some act =>
      rw [initial,a] at ok
      cases ok
      obtain ⟨op,pre,obj⟩ := DateTable.wrote pre obj a
      exact ⟨_,.call op,op.frame,pre,obj⟩

def Claim.ok (out e : Epoch) : Claim → Bool
  | .result b => decide (out = .invalid) == b
  | .stored => decide (out = e)
  | .getter m v => decide (readUTC m e = some v)

inductive Observed (r : Table) (w : World Nat) (i : ObjectId) (out e : Epoch) :
    Claim → Prop where
  | invalid : out = .invalid → Observed r w i out e (.result true)
  | valid : out ≠ .invalid → Observed r w i out e (.result false)
  | stored : Read r w i .getTime e e → out = e → Observed r w i out e .stored
  | getter : Read r w i m e v → Observed r w i out e (.getter m v)

theorem observed (pre : Ready r w) (obj : Holds r.realm w i e) {c}
    (ok : Claim.ok out e c = true) : Observed r w i out e c := by
  cases c with
  | stored => exact .stored (DateTable.time pre obj) (of_decide_eq_true ok)
  | getter m v => exact .getter (DateTable.read pre obj (of_decide_eq_true ok))
  | result b =>
    have h : decide (out = .invalid) = b := eq_of_beq ok
    cases b with
    | false => exact .valid (of_decide_eq_false h)
    | true => exact .invalid (of_decide_eq_true h)

def evaluate (p : Program) : Option Bool := do
    let init ← p.start.eval
    let e ← initial init p.setup
    let input ← p.input.eval
    let inner ← numericEdit .setTime e [input]
    let outer ← numericEdit p.method e [.finite p.answer]
    return (p.count == 1 && !p.claims.isEmpty &&
      p.claims.all (Claim.ok outer.result (outer.slot (inner.slot e))))

def check (p : Program) : Bool := decide (evaluate p = some true)

end JsProof.Test262.DateMutation
