import ObjectTypedConstruction

/-!
ECMA-262 §23.2.5.1 before AllocateTypedArray. Absence of
NewTarget aborts before inspecting the first argument. In the
one-argument primitive branch ToIndex also precedes prototype
lookup, including when the latter would invoke a throwing getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Entry
open Values

open DataViews (Error toIndex)

inductive First where
  | omitted
  | number (v : Number)
  | symbol (i : SymbolId)
  | object (i : ObjectId)
  deriving Repr, Lean.ToExpr

inductive Path where
  | empty
  | size (n : Nat)
  | input (i : ObjectId)
  deriving Repr, Lean.ToExpr

def gate : Option ObjectId → First → Except Error Path
  | none,_ => .error .typeError
  | some _,.omitted => .ok .empty
  | some _,.number v => match toIndex v with
    | .ok n => .ok (.size n)
    | .error e => .error e
  | some _,.symbol _ => .error .typeError
  | some _,.object i => .ok (.input i)

inductive Enter : Option ObjectId → First → Except Error Path → Prop where
  | absent : Enter none actual (.error .typeError)
  | empty : Enter (some i) .omitted (.ok .empty)
  | object : Enter (some i) (.object j) (.ok (.input j))
  | symbol : Enter (some i) (.symbol j) (.error .typeError)
  | size : toIndex x = .ok n → Enter (some i) (.number x) (.ok (.size n))
  | invalid : toIndex x = .error e → Enter (some i) (.number x) (.error e)

theorem gate_iff {t a r} : gate t a = r ↔ Enter t a r := by
  constructor
  · rintro rfl
    cases t with
    | none => exact .absent
    | some id =>
      cases a with
      | omitted => exact .empty
      | object => exact .object
      | symbol => exact .symbol
      | number x =>
        rw [gate]
        cases ok : toIndex x with
        | ok n => exact .size ok
        | error e => exact .invalid ok
  · intro step
    cases step with
    | size ok | invalid ok => rw [gate,ok]
    | _ => rfl

theorem Enter.unique {t a r s} (one : Enter t a r) (two : Enter t a s) : r = s :=
  (gate_iff.mpr one).symm.trans (gate_iff.mpr two)

variable {S A : Type}

def proceed (target : Option ObjectId) (actual : First) (h : Heap S)
    (allocate : Path → Heap S → Except Error A × Heap S) : Except Error A × Heap S :=
  match gate target actual with
  | .error e => (.error e,h)
  | .ok p => allocate p h

theorem early {target actual e} (bad : Enter target actual (.error e))
    (h : Heap S) (next : Path → Heap S → Except Error A × Heap S) :
    proceed target actual h next = (.error e,h) := by
  rw [proceed,gate_iff.mpr bad]

theorem called (a : First) (h : Heap S) (next : Path → Heap S → Except Error A × Heap S) :
    proceed none a h next = (.error .typeError,h) := rfl

theorem bound {n : Nat} (small : n ≤ ArraySearch.limit)
    (op : ConstructorRealm.Ops S) (i : ObjectId) (e : Element) (fallback : ConstructorRealm.Default)
    (h : Heap S) : Enter (some i) (.number (.ofNat n)) (.ok (.size n)) ∧
    Construction.run op e fallback (some i) (.count n) h =
      Outcome.after (ConstructorRealm.read op i fallback h) (Construction.finish e (.count n)) := by
  refine ⟨.size (DataViews.index_natural small),?_⟩
  rw [Construction.run,Construction.Argument.accepts,decide_eq_true small]
  rfl

end JsProof.Objects.TypedArrays.Entry
