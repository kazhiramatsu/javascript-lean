import Test262RegExpBuiltValue

/-! Observable native state of a successful construction. The source
string is observed only through typeof. The proof is uniform in every
choice of EscapeRegExpPattern spelling. Direct lastIndex assertions use
SameValue so that a negative zero expectation is distinguishable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBuilt
open Objects
open Values (Datum)
open RegExpObservation (Field inspect Read read)
open RegExpDisplay (Render)

structure Probe where
  field : Field
  typeOnly : Bool
  same : Bool
  expected : Datum
  deriving Lean.ToExpr, Repr

def visible (field : Field) (typeOnly : Bool) : Bool :=
  match field with
  | .source => typeOnly
  | _ => true

def value (b : Built) (render : Render) : Field → Datum
  | .source => .text (render b.code)
  | .index => .number .posZero
  | .flag f => .flag (b.code.flags.contains f.unit)

def observed (b : Built) (q : Probe) (render : Render) :=
  StringCalls.observe q.typeOnly (value b render q.field)

def probe (b : Built) (q : Probe) :=
  (visible q.field q.typeOnly && inspect b.realm b.id b.code q.field) &&
    decide (Harness.same (observed b q (fun _ => [])) q.expected = q.same)

def Holds (b : Built) (q : Probe) :=
  ∀ render : Render, Read b.realm b.id b.code q.field b.slots render ∧
    q.field.value render b.code = .primitive (value b render q.field) ∧
    (observed b q render = q.expected ↔ q.same = true)

theorem independent (safe : visible q.field q.typeOnly = true)
    (b : Built) (left right : Render) : observed b q left = observed b q right := by
  obtain ⟨f,typed,_,_⟩ := q
  cases f with
  | source => cases typed <;> first | rfl | cases safe
  | _ => rfl

theorem report (ok : probe b q = true) : Holds b q := by
  obtain ⟨property,result⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨safe,readable⟩ := Bool.and_eq_true_iff.mp property
  intro render
  refine ⟨read readable (stored b).1 render,?_,?_⟩
  · cases q.field <;> rfl
  · rw [independent safe b render (fun _ => []),← Harness.same_iff,
      of_decide_eq_true result]

inductive Checked (b : Built) : List Probe → Prop where
  | nil : Checked b []
  | cons : Holds b x → Checked b xs → Checked b (x :: xs)

theorem checked (ok : xs.all (probe b) = true) : Checked b xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (report one) (ih more)

end JsProof.Test262.RegExpBuilt
