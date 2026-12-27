import Test262DynamicDormant

/-!
The only control-flow paths admitted must reach the expression exactly once. This reuses the conditions for dynamic rejection clients. In a strict Script both with forms are excluded. Unsupported loops and untaken branches cannot certify an import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
inductive Target where
  | thenMethod | promise
  deriving Repr

inductive Form where
  | immediate
  | block (labelled : Bool)
  | branch (condition positive braced : Bool)
  | repeatOnce (test : Bool)
  | count (start : Nat)
  | withPlain
  | withRequest (method constructor : Target)
  deriving Repr

structure Program where
  duplicate : Bool
  form : Form
  expr : DynamicSyntax.Expr
  deriving Repr

def Form.surround : Form → ModuleDynamic.Surround
  | .immediate | .withPlain | .withRequest .. => .immediate
  | .block b => .block (if b then some "label" else none)
  | .branch test positive _ => .branch test positive
  | .repeatOnce test => .repeatOnce test
  | .count n => .count n

def Form.requiresSloppy : Form → Bool
  | .withPlain | .withRequest .. => true
  | _ => false

def Form.enabled (strict : Bool) (f : Form) :=
  (!(strict && f.requiresSloppy)) && f.surround.entersOnce

inductive Enters (strict : Bool) : Form → Prop where
  | immediate : Enters strict .immediate
  | block : Enters strict (.block labelled)
  | branch : test = positive → Enters strict (.branch test positive braced)
  | repeatOnce : test = false → Enters strict (.repeatOnce test)
  | count : start = 0 → start+1 ≠ 0 → Enters strict (.count start)
  | withPlain : strict = false → Enters strict .withPlain
  | withRequest : strict = false → Enters strict (.withRequest f c)

theorem enabled_iff (strict : Bool) (f : Form) :
    f.enabled strict = true ↔ Enters strict f := by
  constructor
  · intro h
    rw [Form.enabled,Bool.and_eq_true] at h
    cases f with
    | immediate => exact .immediate
    | block => exact .block
    | branch test arm _ => exact .branch (ModuleDynamic.branch_taken (v := test) (arm := arm) h.2)
    | repeatOnce b => cases b with
      | false => exact .repeatOnce rfl
      | true => cases h.2
    | count n =>
      have ok := ModuleDynamic.count_once (n := n) h.2
      exact .count ok.1 ok.2
    | withPlain => cases strict with
      | false => exact .withPlain rfl
      | true => cases h.1
    | withRequest => cases strict with
      | false => exact .withRequest rfl
      | true => cases h.1
  · intro h
    cases h with
    | immediate | block => cases strict <;> rfl
    | @branch x y b eq => cases eq; cases strict <;> cases x <;> rfl
    | repeatOnce eq => cases eq; cases strict <;> rfl
    | count eq _ => cases eq; cases strict <;> rfl
    | withPlain off | withRequest off => cases off; rfl

theorem sloppy_allowed {f : Form} (h : f.enabled true = true) (strict : Bool) :
    f.enabled strict = true := by
  cases strict with
  | false =>
    rw [Form.enabled,Bool.and_eq_true] at h
    exact h.2
  | true => exact h

end JsProof.Test262.DynamicActive
