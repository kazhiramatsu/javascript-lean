import Test262MathNaNBatch
import Test262NumberText
import Test262NumberSpellingExponent
import Test262Reflexivity

/-!
Seven independent source literals are stored before any loop begins. Every diagnostic concatenation converts only existing numeric reads. A supported spelling has a checked round trip and at most 32 UTF-16 units. The math assertion never compares the diagnostic text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open MathGather (values)


structure Table where
  a : Number
  b : Number
  c : Number
  d : Number
  e : Number
  f : Number
  g : Number
  deriving Repr, Lean.ToExpr

def Table.tail (t : Table) : Vector := [t.b,t.c,t.d,t.e,t.f,t.g]
def Table.vector (t : Table) := t.a :: t.tail

structure Populated (t : Table) : Prop where
  zero : Put [] 0 t.a [t.a]
  one : Put [t.a] 1 t.b [t.a,t.b]
  two : Put [t.a,t.b] 2 t.c [t.a,t.b,t.c]
  three : Put [t.a,t.b,t.c] 3 t.d [t.a,t.b,t.c,t.d]
  four : Put [t.a,t.b,t.c,t.d] 4 t.e [t.a,t.b,t.c,t.d,t.e]
  five : Put [t.a,t.b,t.c,t.d,t.e] 5 t.f [t.a,t.b,t.c,t.d,t.e,t.f]
  six : Put [t.a,t.b,t.c,t.d,t.e,t.f] 6 t.g t.vector
  reads : Reads t.vector

theorem populated (t : Table) : Populated t := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i h
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | i+7 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 i) h)

def short (n : Number) :=
  match NumberText.render n with
  | none => false
  | some s => Strings.allowed s && decide (s.length ≤ 32)

def Printable (n : Number) :=
  ∃ s, NumberText.spelling n = s ∧ NumericText.toNumber s = some (NumberText.canonical n) ∧
    s.Representable ∧ s.length ≤ 32

theorem short_iff : short n = true ↔ Printable n := by
  rw [short]
  constructor
  · intro ok
    cases eq : NumberText.render n with
    | none => rw [eq] at ok; cases ok
    | some s =>
      rw [eq] at ok
      obtain ⟨allowed,size⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,b⟩ := NumberText.render_iff.mp eq
      exact ⟨_,a,b,Strings.allowed_iff.mp allowed,of_decide_eq_true size⟩
  · rintro ⟨s,a,b,c,d⟩
    rw [NumberText.render_iff.mpr ⟨a,b⟩]
    exact Bool.and_eq_true_iff.mpr ⟨Strings.allowed_iff.mpr c,decide_eq_true d⟩

def ready : Vector → Bool
  | [] => true
  | x::xs => short x && ready xs

def PrintableList (xs : Vector) := ∀ n ∈ xs, Printable n

theorem ready_iff : ready xs = true ↔ PrintableList xs := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [ready,Bool.and_eq_true,short_iff,ih]
    constructor
    · rintro ⟨yes,rest⟩ n m
      cases m with
      | head => exact yes
      | tail _ mem => exact rest n mem
    · exact fun q => ⟨q x (.head _),fun n m => q n (.tail _ m)⟩

def usual : Vector :=
  [.negInfinity, NumberSpelling.round true 1 (-15),.negZero,.posZero,
     NumberSpelling.round false 1 (-15),.posInfinity,.nan]

theorem usual_ready : ready usual = true := by kernel_rfl
theorem nan_ready : Printable .nan := short_iff.mp rfl

def printable (xs : Vector) := if xs = usual then true else ready xs

theorem printable_iff : printable xs = true ↔ PrintableList xs := by
  rw [printable,← ready_iff]
  split
  · subst xs
    rw [usual_ready]
  · rfl

theorem pair_print (p : Phase) (r : Row) (x : Printable r.1) (y : Printable r.2) :
    PrintableList (p.row r) := by
  apply ready_iff.mp
  have a := short_iff.mpr x
  have b := short_iff.mpr y
  have c := short_iff.mpr nan_ready
  cases p <;> simp only [Phase.row,ready,a,b,c,Bool.true_and]

theorem from_row {xs : Vector} (p : Phase) (ok : PrintableList xs)
    (m : r ∈ pairs xs ∨ r ∈ product xs xs) : PrintableList (p.row r) := by
  have mapped (a : Vector) (f : Number → Row) {v} (hit : v ∈ a.map f) : ∃ x ∈ a, f x = v := by
    induction a with
    | nil => cases hit
    | cons x rest ih =>
      rw [List.map_cons] at hit
      cases hit with
      | head => exact ⟨x,.head _,rfl⟩
      | tail _ tail =>
        obtain ⟨i,mem,eq⟩ := ih tail
        exact ⟨i,.tail _ mem,eq⟩
  rcases m with hit | hit
  · obtain ⟨i,mem,rfl⟩ := mapped xs _ hit
    exact pair_print p _ (ok i mem) (ok i mem)
  · have aux (ys : Vector) (all : PrintableList ys) (h : r ∈ product ys xs) :
        PrintableList (p.row r) := by
      induction ys with
      | nil => cases h
      | cons y ys ih =>
        rcases List.mem_append.mp h with first | more
        · obtain ⟨i,mem,rfl⟩ := mapped xs _ first
          exact pair_print p _ (all y (.head _)) (ok i mem)
        · exact ih (fun n a => all n (.tail _ a)) more
    exact aux xs ok hit

theorem note (op : Operation) (ok : PrintableList xs) (hit : ns ∈ log op xs) :
    PrintableList ns := by
  have mapped (p : Phase) (rows : List Row) (m : ns ∈ rows.map p.row) :
      ∃ r ∈ rows, ns = p.row r := by
    induction rows with
    | nil => cases m
    | cons r rest ih =>
      rw [List.map_cons] at m
      cases m with
      | head => exact ⟨r,.head _,rfl⟩
      | tail _ tail =>
        obtain ⟨r,mem,eq⟩ := ih tail
        exact ⟨r,.tail _ mem,eq⟩
  have doubles (mem : ns ∈ pairLog xs) : PrintableList ns := by
    rcases List.mem_append.mp mem with a | a
    · obtain ⟨r,m,rfl⟩ := mapped .ab _ a
      exact from_row _ ok (.inl m)
    · obtain ⟨r,m,rfl⟩ := mapped .ba _ a
      exact from_row _ ok (.inl m)
  cases op with
  | angle => exact doubles hit
  | extreme g =>
    rcases List.mem_append.mp hit with a | a
    · rcases List.mem_append.mp a with b | b
      · have e := List.mem_singleton.mp b
        subst ns
        exact fun _ h => (List.mem_singleton.mp h).symm ▸ nan_ready
      · exact doubles b
    · rcases List.mem_append.mp a with b | b
      · rcases List.mem_append.mp b with c | c
        · obtain ⟨r,m,rfl⟩ := mapped .abc _ c
          exact from_row _ ok (.inr m)
        · obtain ⟨r,m,rfl⟩ := mapped .bac _ c
          exact from_row _ ok (.inr m)
      · obtain ⟨r,m,rfl⟩ := mapped .bca _ b
        exact from_row _ ok (.inr m)

end JsProof.Test262.MathNaN
