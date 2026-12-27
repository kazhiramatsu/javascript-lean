import Test262DataViewResizeSyntax

/-! Pure numeric operand conversions. Value conversion for a setter
runs before either the view check or the operation-width check. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews Resizable TypedArrayBrands

def Numeric.eval : Numeric → V
  | .number n => TypedArrayBrands.number n
  | .big n => .primitive (.big (Int.ofNat n))
  | .negZero => .primitive (.number .negZero)

def Numeric.bigint : Numeric → Bool
  | .big _ => true
  | _ => false

def Numeric.convert (x : Numeric) (big : Bool) : Except DataViews.Error V :=
  if x.bigint = big then .ok x.eval else .error .typeError

theorem numeric_conversion (x : Numeric) (big : Bool) (h : DataViewRange.State) :
    DataViewRange.valuePlan h x.eval big =
      some (.result (x.convert big)) := by
  cases x <;> cases big <;> rfl

def Expected.eval : Expected → V
  | .undefined => .undef
  | .value n => n.eval

def Call.valid (c : Call) : Bool := decide (c.index ≤ 4096 ∧ c.value.isSome = c.op.write)

def Call.inputs (c : Call) (b : Block) : Conversions Unit :=
  {index := fun _ => (.ok c.index,())
   value := fun big _ =>
     match c.value with
     | none => (.error .typeError,())
     | some x => (x.convert big,())
   little := c.little
   observe := fun _ => capacity b}

theorem Call.toIndex {c : Call} (ok : c.valid = true) (h : DataViewRange.State) (b : Block) :
    DataViewRange.indexPlan h (number c.index) =
      some (.result ((c.inputs b).index ()).1) := by
  have small := (of_decide_eq_true ok).1
  exact (DataViewRange.numeric_domains h (.ofNat c.index) 0).1.trans
    (congrArg (fun v => some (DataViewRange.Plan.result v)) (exact_index small))

def Call.agrees (c : Call) : Bool :=
  match c.value with
  | none => !c.op.write
  | some x => c.op.write && decide (x.bigint = c.op.format.big)

theorem Call.payload {c : Call} (yes : c.agrees = true) (b : Block) :
    DataViews.payload c.op (c.inputs b) () = (.ok (c.value.map Numeric.eval),()) := by
  rw [Call.agrees] at yes
  cases arg : c.value with
  | none =>
    rw [arg] at yes
    cases set : c.op.write with
    | false => rw [DataViews.payload,set];rfl
    | true => rw [set] at yes;cases yes
  | some x =>
    rw [arg] at yes
    obtain ⟨set,domain⟩ := (Bool.and_eq_true _ _).mp yes
    rw [DataViews.payload,set]
    dsimp only [Call.inputs]
    rw [arg]
    dsimp only
    rw [Numeric.convert,ite_eq_left (of_decide_eq_true domain)];rfl

def Call.ready (c : Call) (s : Setup) (b : Block) :=
  DataViews.prepare s.slots receiver c.op (c.inputs b) ()

def Call.Prepared (c : Call) (s : Setup) (b : Block) (o : Except Failure Access) :=
  Prepares s.slots receiver c.op (c.inputs b) () (o,())

theorem Call.ready_iff {c : Call} {s : Setup} {b : Block} {o : Except Failure Access} :
    c.ready s b = (o,()) ↔ c.Prepared s b o := prepares_iff

theorem Call.linked (c : Call) : DataViewTable.signature c.op ∈ Properties.standard "DataView" :=
  DataViewTable.listed c.op

end JsProof.Test262.DataViewResize
