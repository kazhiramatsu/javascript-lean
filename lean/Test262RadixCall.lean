import Test262RadixDigit
import Test262BoxedReceiver

/-! Number.prototype.toString uses the primitive receiver even when
lookup needs a temporary wrapper. A constructed Number and its prototype
instead supply their own [[NumberData]]. Radix conversion precedes
rendering, including for zero and non-finite values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRadix
open Values Objects
open BoxedBrand (World Family initial freshId cell keeps link familyNode home
  ThisValue unbox unbox_iff)
open ArraySearch (Offset truncate)

inductive Target where
  | primitive (n : Number)
  | constructed (n : Number)
  | prototype
  deriving Lean.ToExpr

def Target.number : Target → Number
  | .primitive n | .constructed n => n
  | .prototype => .posZero

def Target.heap : Target → World
  | .prototype => initial
  | .primitive n | .constructed n =>
    (BoxedBrand.Receiver.number n).heap .posZero

def Target.base : Target → ObjectId
  | .prototype => Family.number.proto
  | _ => freshId

def Target.receiver : Target → Objects.Value
  | .primitive n => .primitive (.number n)
  | .constructed _ => .object freshId
  | .prototype => .object Family.number.proto

def methodId : ObjectId := 10

def Resolved (x : Target) : Prop :=
  ∀ call : Calls BoxedBrand.State, Get call x.heap x.base (PrimitiveHome.key "toString")
    x.receiver 2 (.normal (.object methodId),x.heap)

theorem resolves (x : Target) : Resolved x := by
  intro call
  have key : (familyNode .number).own (PrimitiveHome.key "toString") = some (link methodId) := rfl
  cases x with
  | prototype => exact ⟨_,.own (home .number) key,.data⟩
  | primitive n | constructed n =>
    let obj := BoxedBrand.Receiver.number n
    exact ⟨_,.parent (cell obj .posZero) rfl rfl
      (.own (keeps obj .posZero (home .number)) key),.data⟩

theorem receiver (x : Target) :
    ThisValue .number x.heap.extra.slots x.receiver (.number x.number) := by
  cases x with
  | primitive => exact .direct rfl
  | constructed n => exact .boxed (BoxedBrand.payload (.number n) .posZero) rfl
  | prototype => exact BoxedBrand.prototype_slot .number

inductive Argument where
  | omitted
  | undefined
  | null
  | numeric (value : Number)
  deriving Lean.ToExpr

def Argument.offset : Argument → Offset
  | .omitted | .undefined => .natural 10
  | .null => truncate .posZero
  | .numeric n => truncate n

inductive Outcome where
  | range
  | text (units : Text)
  deriving DecidableEq, Lean.ToExpr

instance validDecidable (r : Nat) : Decidable (Valid r) :=
  inferInstanceAs (Decidable (2 ≤ r ∧ r ≤ 36))

def converted (n : Number) (a : Argument) : Option Outcome :=
  match a.offset with
  | .natural r => if Valid r then (render r n).map Outcome.text else some .range
  | _ => some .range

def OutputFor (n : Number) (a : Argument) : Outcome → Prop
  | .text units => ∃ r, a.offset = .natural r ∧ Valid r ∧ Spells r n units
  | .range => ∀ r, a.offset = .natural r → ¬ Valid r

theorem converted_iff :
    converted n a = some out ↔ OutputFor n a out := by
  unfold converted
  cases out with
  | range =>
    rw [OutputFor]
    cases e : a.offset with
    | natural r =>
      dsimp only
      split
      next h =>
        cases render r n <;> exact ⟨(fun bad => by cases bad),fun fail => (fail r rfl h).elim⟩
      next h => exact ⟨fun _ _ eq => by cases eq; exact h,fun _ => rfl⟩
    | _ => exact ⟨(fun _ _ eq => by cases eq),fun _ => rfl⟩
  | text units =>
    rw [OutputFor]
    cases e : a.offset with
    | natural r =>
      dsimp only
      split
      next h =>
        constructor
        · intro ok
          cases eq : render r n with
          | none => rw [eq] at ok; cases ok
          | some t =>
            rw [eq] at ok
            cases ok
            exact ⟨r,rfl,h,spelled h eq⟩
        · rintro ⟨_,eq,_,spec⟩
          cases eq
          rw [(render_iff h).mpr spec]
          rfl
      next h =>
        exact ⟨(fun bad => by cases bad),fun ⟨_,eq,yes,_⟩ => by cases eq; exact (h yes).elim⟩
    | _ => exact ⟨(fun bad => by cases bad),fun ⟨_,eq,_⟩ => by cases eq⟩

def evaluate (x : Target) (a : Argument) : Option Outcome := do
  let .number n ← unbox .number x.heap.extra.slots x.receiver | none
  converted n a

theorem evaluate_iff :
    evaluate x a = some out ↔ Resolved x ∧
      ThisValue .number x.heap.extra.slots x.receiver (.number x.number) ∧
      OutputFor x.number a out := by
  rw [evaluate,unbox_iff.mpr (receiver x)]
  exact ⟨fun h => ⟨resolves _,receiver _,converted_iff.mp h⟩,fun h => converted_iff.mpr h.2.2⟩

theorem invalid_first (x : Target) (a : Argument) (outside : ∀ r, a.offset = .natural r → ¬ Valid r) :
    evaluate x a = some .range := evaluate_iff.mpr ⟨resolves _,receiver _,outside⟩

end JsProof.Test262.NumberRadix
