import ObjectTypedArray

/-! Constructor and argument-factory order of the pinned
testTypedArray.js helper. The feature switches describe the optional
factories in the harness. No callback is assumed to succeed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayFamily
open Objects.TypedArrays

inductive Family where
  | numeric | big | all
  deriving Repr, DecidableEq, Lean.ToExpr

def floats (float16 : Bool) : List Element :=
  [.float64,.float32] ++ (if float16 then [.float16] else [])

def integers : List Element :=
  [.int32,.int16,.int8,.uint32,.uint16,.uint8,.clamped]

def bigints : List Element := [.bigInt64,.bigUint64]

def Family.elements (float16 : Bool) : Family → List Element
  | .numeric => floats float16 ++ integers
  | .big => bigints
  | .all => floats float16 ++ integers ++ bigints

def Family.contains (family : Family) (e : Element) : Bool :=
  match family,e with
  | .all,_ => true
  | .numeric,.bigInt64 | .numeric,.bigUint64 => false
  | .numeric,_ => true
  | .big,.bigInt64 | .big,.bigUint64 => true
  | .big,_ => false

theorem Family.sizes (float16 : Bool) :
    (elements float16 .numeric).length = (if float16 then 10 else 9) ∧
    (elements float16 .big).length = 2 ∧
    (elements float16 .all).length = (if float16 then 12 else 11) := by
  cases float16 <;> exact ⟨rfl,rfl,rfl⟩

theorem Family.nonempty (family : Family) (float16 : Bool) :
    family.elements float16 ≠ [] := by cases family <;> cases float16 <;> intro bad <;> cases bad

private def appears (kind : Element) : List Element → Bool
  | [] => false
  | x :: rest => decide (kind = x) || appears kind rest

private theorem appears_iff {kind : Element} {xs : List Element} :
    appears kind xs = true ↔ kind ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun bad => by cases bad),(fun bad => by cases bad)⟩
  | cons x xs ih =>
    rw [appears,List.mem_cons,Bool.or_eq_true,decide_eq_true_eq,ih]

theorem Family.admitted (family : Family) (kind : Element) (float16 : Bool) :
    kind ∈ family.elements float16 ↔ family.contains kind = true ∧
      (float16 = true ∨ kind ≠ .float16) := by
  rw [← appears_iff]
  cases family <;> cases kind <;> cases float16 <;> decide

inductive Factory where
  | passthrough | array | arrayLike | iterable | buffer
  | resizable | grown | shrunk | immutable
  deriving Repr, DecidableEq, Lean.ToExpr

structure Features where
  iterable : Bool
  resizable : Bool
  immutable : Bool
  deriving Repr, Lean.ToExpr

def Features.factories (f : Features) : List Factory :=
  [.passthrough,.array,.arrayLike] ++ (if f.iterable then [.iterable] else []) ++
    [.buffer] ++ (if f.resizable then [.resizable,.grown,.shrunk] else []) ++
    (if f.immutable then [.immutable] else [])

def Features.direct (f : Features) : List Factory :=
  f.factories.filter fun factory => decide (factory = .passthrough)

theorem Features.only_passthrough (f : Features) : f.direct = [.passthrough] := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> rfl

-- The selected helper iterates factories on the outside and constructors
-- on the inside. The callback in this fragment ignores the second bound
-- argument. Evaluation proceeds in this order and stops at the first error.
inductive Visits (success : Element → Prop) : List Element → Prop where
  | nil : Visits success []
  | next : success kind → Visits success rest → Visits success (kind :: rest)

theorem visits_iff {f : Element → Prop} {xs : List Element} :
    Visits f xs ↔ ∀ e ∈ xs, f e := by
  constructor
  · intro steps
    induction steps with
    | nil => intro e empty;cases empty
    | next first _ ih =>
      intro e mem
      cases mem with
      | head => exact first
      | tail _ later => exact ih e later
  · intro every
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .next (every _ (.head _)) (ih fun e mem => every e (.tail _ mem))

theorem visits_nonempty {family : Family} {f : Element → Prop} {enabled : Bool}
    (ok : Visits f (family.elements enabled)) :
    ∃ e, family.contains e = true ∧ f e := by
  have nonempty := family.nonempty enabled
  suffices ∃ e, e ∈ family.elements enabled from by
    obtain ⟨e,mem⟩ := this
    exact ⟨e,((family.admitted e enabled).mp mem).1,visits_iff.mp ok e mem⟩
  cases eq : family.elements enabled with
  | nil => exact False.elim (nonempty eq)
  | cons e rest => exact ⟨e,.head _⟩

end JsProof.Test262.TypedArrayFamily
