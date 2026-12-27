import ObjectArraySearchWindow
import ObjectRules
import ObjectAssignBox

/-! Search compares ECMAScript values without coercing the needle. An
indexed property missing from the whole prototype chain is skipped by
indexOf and lastIndexOf. Includes invokes Get even when a HasProperty
probe would report false. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySearch
open Values

def equal (m : Method) : Value → Value → Bool
  | .primitive (.number a),.primitive (.number b) =>
    match m with
    | .includes => a.sameValueZero b
    | _ => a.strictEqual b
  | a,b => decide (a = b)

def answer : Method → Option Nat → Value
  | .includes,i => .primitive (.flag i.isSome)
  | _,none => .primitive (.number (.ofInt (-1)))
  | _,some n => .primitive (.number (.ofNat n))

theorem nan_policy :
    equal .includes (.primitive (.number .nan)) (.primitive (.number .nan)) = true ∧
    equal .indexOf (.primitive (.number .nan)) (.primitive (.number .nan)) = false ∧
    equal .lastIndexOf (.primitive (.number .nan)) (.primitive (.number .nan)) = false :=
  ⟨rfl,rfl,rfl⟩

theorem zeros (m : Method) :
    equal m (.primitive (.number .posZero)) (.primitive (.number .negZero)) = true ∧
    equal m (.primitive (.number .negZero)) (.primitive (.number .posZero)) = true := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem uncoerced (m : Method) (id : ObjectId) (x : Datum) :
    equal m (.object id) (.primitive x) = false ∧ equal m (.primitive x) (.object id) = false :=
  by cases x <;> exact ⟨rfl,rfl⟩

theorem object_identity (m : Method) (i j : ObjectId) :
    equal m (.object i) (.object j) = true ↔ i = j := by
  exact ⟨fun eq => Value.object.inj (of_decide_eq_true eq),fun eq => decide_eq_true (congrArg _ eq)⟩

structure Ops (S : Type) where
  box : Heap S → Value → Option (Outcome S ObjectId)
  get : Heap S → ObjectId → Key → Option (Outcome S Value)
  has : Heap S → ObjectId → Key → Option (Outcome S Bool)
  convert : Heap S → Value → Option (Outcome S Offset)

variable {S : Type}

def ordinary (call : Calls S)
    (box : Heap S → Value → Option (Outcome S ObjectId))
    (convert : Heap S → Value → Option (Outcome S Offset)) : Ops S where
  box := box
  convert := convert
  get h i key := Objects.get call h i key (.object i) h.nodes.length
  has h i key := (search h i key h.nodes.length).map (fun hit => (.normal hit.isSome,h))

def read (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) :
    Option (Outcome S (Option Value)) :=
  (ops.get h i k).map (Outcome.map some)

def probe (ops : Ops S) (m : Method) (h : Heap S) (i : ObjectId) (index : Nat) :
    Option (Outcome S (Option Value)) :=
  let k := Assign.indexKey index
  match m with
  | .includes => read ops h i k
  | _ =>
    (ops.has h i k).bind fun found =>
      Outcome.bind found (fun present next =>
        if present then read ops next i k else some (.normal none,next))

-- none requests the next position. A terminal result is a hit or the
-- unchanged ECMAScript exception.
def decideStep (m : Method) (needle : Value) (index : Nat) :
    Completion (Option Value) → Option (Completion (Option Nat))
  | .typeError => some .typeError
  | .throwValue e => some (.throwValue e)
  | .normal none => none
  | .normal (some v) => if equal m v needle then some (.normal (some index)) else none

variable {ops : Ops S} {h t u : Heap S} {i : ObjectId} {k : Nat}
  {m : Method} {v needle error : Value}

theorem includes_get (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Nat) :
    probe ops .includes h i k = read ops h i (Assign.indexKey k) := rfl

theorem missing (indexed : m ≠ .includes)
    (absent : ops.has h i (Assign.indexKey k) = some (.normal false,t)) :
    probe ops m h i k = some (.normal none,t) := by
  cases m with
  | includes => exact (indexed rfl).elim
  | _ => simp only [probe,absent,Option.bind,Outcome.bind]; rfl

theorem present (indexed : m ≠ .includes)
    (found : ops.has h i (Assign.indexKey k) = some (.normal true,t)) :
    probe ops m h i k = read ops t i (Assign.indexKey k) := by
  cases m with
  | includes => exact (indexed rfl).elim
  | _ => simp only [probe,found,Option.bind,Outcome.bind,ite_true]

theorem has_throws (indexed : m ≠ .includes)
    (bad : ops.has h i (Assign.indexKey k) = some (.throwValue error,t)) :
    probe ops m h i k = some (.throwValue error,t) := by
  cases m with
  | includes => exact (indexed rfl).elim
  | _ => simp only [probe,bad,Option.bind,Outcome.bind]

theorem read_throws (bad : ops.get h i (Assign.indexKey k) = some (.throwValue error,t)) :
    read ops h i (Assign.indexKey k) = some (.throwValue error,t) := by
  rw [read,bad]
  rfl

theorem hit_iff {result : Completion (Option Value)} {answer : Nat} :
    decideStep m needle k result = some (.normal (some answer)) ↔
      answer = k ∧ ∃ v, result = .normal (some v) ∧ equal m v needle = true := by
  constructor
  · intro ok
    cases result with
    | normal x =>
      cases x with
      | none => cases ok
      | some item =>
        rw [decideStep] at ok
        split at ok
        · next same => cases ok; exact ⟨rfl,item,rfl,same⟩
        · cases ok
    | _ => cases ok
  · rintro ⟨rfl,_,rfl,same⟩
    rw [decideStep,ite_eq_left same]

theorem skipped_iff {result : Completion (Option Value)} :
    decideStep m needle k result = none ↔
      result = .normal none ∨ ∃ v, result = .normal (some v) ∧ equal m v needle = false := by
  constructor
  · intro ok
    cases result with
    | normal x =>
      cases x with
      | none => exact .inl rfl
      | some item =>
        rw [decideStep] at ok
        split at ok
        · cases ok
        · next diff => exact .inr ⟨item,rfl,Bool.eq_false_iff.mpr diff⟩
    | _ => cases ok
  · rintro (rfl|⟨_,rfl,diff⟩)
    · rfl
    · rw [decideStep,diff]; rfl

end JsProof.Objects.ArraySearch
