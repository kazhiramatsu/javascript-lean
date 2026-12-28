import Test262KeyOperandAccess

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand
open Objects
open Values (Text Datum)

inductive Test where
  | owns (x : String) (k : Text)
  | marker (x : String) (expected : Bool)
  | defined
  | value (expected : Datum)
  deriving Repr, Lean.ToExpr

abbrev Answer := Objects.Completion V

def observe (h : World) (r : Answer) : Test → Bool
  | .marker x b => decide (h.extra.flags.lookup x = some b)
  | .owns x k => Id.run do
    let some i := h.extra.data.lookup x | return false
    let some o := h.node i | return false
    return decide (lookup h i hasOwnKey = some (.object hasOwnId)) && (o.own (.string k)).isSome
  | .defined => match r with | .normal (.object _) => true | _ => false
  | .value v => match r with
    | .normal (.object j) => decide (lookup h j IntrinsicOwn.Part.value.key = some (.primitive v))
    | _ => false

def Holds (h : World) (r : Answer) : Test → Prop
  | .marker x b => h.extra.flags.lookup x = some b
  | .owns x k => ∃ i o d, h.extra.data.lookup x = some i ∧ h.node i = some o ∧
      lookup h i hasOwnKey = some (.object hasOwnId) ∧ o.own (.string k) = some d
  | .defined => ∃ j, r = .normal (.object j)
  | .value v => ∃ j, r = .normal (.object j) ∧
      lookup h j IntrinsicOwn.Part.value.key = some (.primitive v)

variable {h : World} {r : Answer}

theorem holds {test} (ok : observe h r test = true) : Holds h r test := by
  cases test with
  | marker => rw [Holds];exact of_decide_eq_true ok
  | owns x k =>
    dsimp only [observe] at ok
    cases hit : h.extra.data.lookup x with
    | none => rw [hit] at ok; cases ok
    | some i =>
      rw [hit] at ok
      dsimp only at ok
      cases read : h.node i with
      | none => rw [read] at ok;cases ok
      | some o =>
        rw [read] at ok
        obtain ⟨call,yes⟩ := Bool.and_eq_true_iff.mp ok
        cases own : o.own (.string k) with
        | none => rw [own] at yes;cases yes
        | some d => exact ⟨i,o,d,hit,read,of_decide_eq_true call,own⟩
  | defined =>
    cases r with
    | normal v => cases v with
      | object j => exact ⟨j,rfl⟩
      | _ => cases ok
    | _ => cases ok
  | value v =>
    cases r with
    | normal w => cases w with
      | object j => exact ⟨j,rfl,of_decide_eq_true ok⟩
      | _ => cases ok
    | _ => cases ok

def answers (h : World) (r : Answer) : List Test → Bool
  | [] => true
  | t::ts => observe h r t && answers h r ts

theorem observed {xs : List Test} (ok : answers h r xs = true) :
    ∀ t ∈ xs, Holds h r t := by
  induction xs with
  | nil => intro t mem;cases mem
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro t mem
    cases mem with
    | head => exact holds a
    | tail _ rest => exact ih b t rest

end JsProof.Test262.KeyOperand
