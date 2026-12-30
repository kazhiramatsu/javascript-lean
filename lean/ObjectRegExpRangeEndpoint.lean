import ObjectRegExpCharacterSet
import ObjectAssign

/-! Unicode ClassAtom endpoints. The core decoder distinguishes
characters from the six ClassEscape forms. No inference of an early
error is made from the core parser returning none. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRangeInvalid
open Values (Text)
open RegExpCore (Member)

inductive Endpoint where
  | point (u : Nat)
  | digit (positive : Bool)
  | word (positive : Bool)
  | space (positive : Bool)
  deriving Lean.ToExpr, Repr, DecidableEq

def Endpoint.member : Endpoint → Member
  | .point u => .atom (.literal u)
  | .digit true => .atom .digit
  | .digit false => .except (.atom .digit)
  | .word true => .atom .wordChar
  | .word false => .except (.atom .wordChar)
  | .space true => .space
  | .space false => .except .space

def Endpoint.set : Endpoint → Bool
  | .point _ => false
  | _ => true

def classify : Member → Option Endpoint
  | .atom (.literal u) => some (.point u)
  | .atom .digit => some (.digit true)
  | .except (.atom .digit) => some (.digit false)
  | .atom .wordChar => some (.word true)
  | .except (.atom .wordChar) => some (.word false)
  | .space => some (.space true)
  | .except .space => some (.space false)
  | _ => none

theorem classified (ok : classify m = some a) : m = a.member := by
  unfold classify at ok
  split at ok <;> cases ok <;> rfl

theorem completeness (a : Endpoint) : classify a.member = some a := by
  cases a with
  | point => rfl
  | digit p | word p | space p => cases p <;> rfl

def decode (xs : Text) : Option (Endpoint × Text) := do
  let (m,t) ← RegExpCharacter.item true xs
  return (← classify m,t)

theorem decoded : decode xs = some (a,t) ↔ RegExpCharacter.item true xs = some (a.member,t) := by
  constructor
  · intro ok
    obtain ⟨⟨m,u⟩,h,b⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨e,c,d⟩ := Objects.Assign.bind_some_iff.mp b
    cases d
    rw [h,classified c]
  · intro hit
    unfold decode
    exact Objects.Assign.bind_some_iff.mpr ⟨_,hit,
      Objects.Assign.bind_some_iff.mpr ⟨_,completeness a,rfl⟩⟩

inductive Error : Endpoint → Endpoint → Prop where
  | left : a.set = true → Error a b
  | right : b.set = true → Error a b
  | decreasing : b < a → Error (.point a) (.point b)

def invalid : Endpoint → Endpoint → Bool
  | .point a,.point b => decide (b < a)
  | _,_ => true

theorem invalid_iff {a b : Endpoint} : invalid a b = true ↔ Error a b := by
  cases a <;> cases b <;> try exact ⟨fun _ => .left rfl,fun _ => rfl⟩
  all_goals try exact ⟨fun _ => .right rfl,fun _ => rfl⟩
  exact ⟨fun ok => .decreasing (of_decide_eq_true ok),fun why => by
    cases why with
    | left eq | right eq => cases eq
    | decreasing lt => exact decide_eq_true lt⟩

end JsProof.Objects.RegExpRangeInvalid
