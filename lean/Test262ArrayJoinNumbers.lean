import Test262ArrayJoinNumbersGroup
import Test262ArrayJoinNumbersLoop

/-!
ECMA-262 (2025) §6.1.6.1.20 recommends choosing a closest
significand among shortest decimals. The conditional conclusion
identifies exactly the observations required on these inputs, with no
restriction on all other outputs of the host's formatter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayJoin (item)

inductive Assertions (format : Format) (r : Row) : List Query → Prop
  | nil : Assertions format r []
  | next : Joined format r q → (q.label ++ r.expected).length ≤ 256 →
      Assertions format r qs → Assertions format r (q::qs)

inductive Runs (format : Format) (p : Program) : Nat → List Row → Prop
  | done : Guard p.rows i false → i = p.rows.length → Runs format p i []
  | next : Guard p.rows i true → References p.rows i r → Assertions format r p.queries →
      Increment i → Runs format p (i+1) rs → Runs format p i (r::rs)

def Agrees (format : Format) (p : Program) :=
  ∀ r ∈ p.rows, format r.value = NumberText.spelling r.value

def Passed (p : Program) :=
  (∀ r ∈ p.rows, Valid r) ∧
  Runs NumberText.spelling p 0 p.rows ∧
  ∀ format, Runs format p 0 p.rows ↔ Agrees format p

def first : List Query → Bool
  | [] => false
  | q::_ => !q.pair

def verify (p : Program) : Bool :=
  decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) &&
    first p.queries && p.queries.all Query.check

variable {p : Program} {rs : List Row} {qs : List Query}
  {i : Nat} {r : Row} {format : Format}

theorem tested (bound : r.expected.length ≤ 128) (same : format r.value = r.expected)
    (ok : ∀ q ∈ qs, q.check = true) : Assertions format r qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    obtain ⟨joined,room⟩ := join bound same (ok q (.head _))
    exact .next joined room (ih (fun x h => ok x (.tail _ h)))

theorem visited (size : p.rows.length ≤ Arrays.maxLength)
    (validRows : ∀ r ∈ p.rows, Valid r)
    (ok : ∀ q ∈ p.queries, q.check = true)
    (same : Agrees format p)
    (bound : i + rs.length = p.rows.length)
    (rows : ∀ j x, item rs j = some x → item p.rows (i+j) = some x)
    (inside : ∀ x ∈ rs, x ∈ p.rows) : Runs format p i rs := by
  induction rs generalizing i with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at bound
    have gate := gate size (Nat.le_of_eq bound)
    rw [decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_eq bound.symm))] at gate
    exact .done gate bound
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc] at bound
    have lt : i < p.rows.length := bound ▸ Nat.le_add_right (i+1) xs.length
    have gate := gate size (Nat.le_of_lt lt)
    rw [decide_eq_true lt] at gate
    have mem := inside x (.head _)
    have valid := validRows x mem
    refine .next gate (reads size (rows 0 x rfl)) (tested valid.width ((same x mem).trans valid.text) ok)
      (increments size lt) (ih bound ?_ (fun y h => inside y (.tail _ h)))
    intro j y hit
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact rows (j+1) y hit

theorem forced (single : first qs = true) (ran : Assertions format r qs) :
    format r.value = r.expected := by
  cases ran with
  | nil => cases single
  | @next q _ actual =>
    have no : q.pair = false := by
      cases eq : q.pair
      · rfl
      · rw [first,eq] at single;cases single
    exact necessary no actual

theorem required (single : first p.queries = true) (ran : Runs format p i rs) :
    ∀ r ∈ rs, format r.value = r.expected := by
  induction ran with
  | done => intro x h;cases h
  | next _ _ actual _ _ ih =>
    intro x member
    cases member with
    | head => exact forced single actual
    | tail _ mem => exact ih _ mem

theorem sound (rows : ∀ r ∈ p.rows, Valid r) (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  have size : 0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength := of_decide_eq_true ok.1.1
  have forward : ∀ f, Agrees f p → Runs f p 0 p.rows := by
    intro f h
    refine visited size.2 rows ok.2 h (Nat.zero_add _) ?_ (fun _ m => m)
    intro j _ hit
    rw [Nat.zero_add]
    exact hit
  refine ⟨rows,forward _ (fun _ _ => rfl),fun f => ⟨?_,forward f⟩⟩
  intro ran r mem
  exact (required ok.1.2 ran r mem).trans (rows r mem).text.symm

end JsProof.Test262.ArrayJoinNumbers
