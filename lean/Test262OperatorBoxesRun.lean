import Test262OperatorBoxesInput

/-!
The dummy ToNumber name is ordinary data. Unary plus uses the same numeric conversion as subtraction on the admitted non-BigInt values. Distinguish Boolean comparison inside isNaN from testing a result outside the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)

inductive Test where
  | append (expected : Text)
  | plus (expected : Number)
  | reciprocal (expected : Number)
  | nan (expected : Bool)
  | inner (rhs : Bool)
  deriving Repr, Lean.ToExpr

def convert (h : World) (v : V) : Test → Option (Outcome State V)
  | .append _ => Objects.Compound.calculate arithmetic .add h v (.primitive (.text []))
  | _ => Objects.Compound.convert arithmetic .sub h v

def Converted (h : World) (v : V) (test : Test) (out : Outcome State V) : Prop :=
  match test with
  | .append _ => Objects.Compound.Calculated arithmetic .add h v (.primitive (.text [])) out
  | _ => Objects.Compound.Converted arithmetic .sub h v out

theorem convert_iff {h v test out} : convert h v test = some out ↔ Converted h v test out := by
  cases test
  · exact Objects.Compound.calculate_iff
  all_goals exact Objects.Compound.convert_iff

def boolean (h : World) (x : V) (b : Bool) : Option World := do
  let (v,t) ← normal (BinaryScript.invoke false .isNaN (some x) h)
  guard (ObjectBox.strict v (flag b))
  pure t

def compare (h : World) (value : V) : Test → Option World
  | .append s => if ObjectBox.strict value (.primitive (.text s)) then some h else none
  | .plus n => if ObjectBox.strict value (.primitive (.number n)) then some h else none
  | .reciprocal n => do
    let .normal v ← Compound.compute .div (num 1) value | none
    guard (ObjectBox.strict v (.primitive (.number n)))
    pure h
  | .nan expected => boolean h value expected
  | .inner rhs => boolean h (flag (!ObjectBox.strict value (flag rhs))) false

/-- This test compares the value to a Boolean before calling isNaN.
Its success alone says nothing about an underlying numeric NaN. -/
theorem comparison_first (h v b) : compare h v (.inner b) = some h := by
  rw [compare]
  cases ObjectBox.strict v (flag b) <;> rfl

theorem numeric_nan (h b) :
    compare h (.primitive (.number .nan)) (.nan b) = some h ↔ b = true := by
  cases b
  · exact ⟨nofun,nofun⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

structure Row where
  source : Input
  test : Test
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def step (h : World) (row : Row) : Option World := do
  let (v,t) ← init h row.source
  let (.normal x,u) ← convert t v row.test | none
  compare u x row.test

def Observed (h : World) (row : Row) (w : World) :=
  ∃ v t x u, Introduced h row.source v t ∧ Converted t v row.test (.normal x,u) ∧
    compare u x row.test = some w

theorem step_iff {h row t} : step h row = some t ↔ Observed h row t := by
  constructor
  · intro run
    obtain ⟨⟨v,u⟩,read,rest⟩ := Assign.bind_some_iff.mp run
    obtain ⟨⟨c,w⟩,coercion,last⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | throwValue | typeError => cases last
    | normal x => exact ⟨v,u,x,w,init_iff.mp read,convert_iff.mp coercion,last⟩
  · rintro ⟨v,u,x,w,read,coercion,last⟩
    exact Assign.bind_some_iff.mpr ⟨_,init_iff.mpr read,
      Assign.bind_some_iff.mpr ⟨_,convert_iff.mpr coercion,last⟩⟩

def run : Program → World → Option World
  | [],h => some h
  | row :: rest,h => (step h row).bind (run rest)

inductive Executed : Program → World → World → Prop where
  | done : Executed [] h h
  | next : Observed h row t → Executed rest t w → Executed (row::rest) h w

theorem run_iff {p h t} : run p h = some t ↔ Executed p h t := by
  constructor
  · induction p generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons row rest ih =>
      intro ok
      obtain ⟨u,hit,tail⟩ := Assign.bind_some_iff.mp ok
      exact .next (step_iff.mp hit) (ih tail)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih⟩

theorem deterministic (a : Executed p h t) (b : Executed p h w) : t = w :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def approved (p : Program) := (run p initial).isSome
def Runs (p : Program) := ∃ t, Executed p initial t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases hit : run p initial with
    | none => intro x; cases x
    | some t => exact fun _ => ⟨t,run_iff.mp hit⟩
  · rintro ⟨t,ok⟩
    rw [approved,run_iff.mpr ok]
    rfl

end JsProof.Test262.OperatorBoxes
