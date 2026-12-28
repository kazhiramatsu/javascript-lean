import Test262AnnexEval

/-!
Edition 16 B.3.2.3 tests each proposed extra var independently. A simple catch identifier has the B.3.4 exception. A catch binding pattern, loop lexical binding, or enclosing lexical declaration blocks a conflicting replacement. The declaration itself remains a valid nested lexical function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open AnnexEval (Name Form Home State bindings)
open GeneratorMeta (key)

/-- The syntax error introduced by replacing a nested function with var
depends on the declarator or parameter above it, up to this eval body. -/
inductive Boundary where
  | scriptLet | blockLet | switchLet | forLet | forIn | forOf
  | patternCatch | simpleCatch
  deriving Lean.ToExpr

structure Fence where
  position : Boundary
  binding : Name

def Boundary.constrains : Boundary → Bool
  | .simpleCatch => false
  | _ => true

def rejects (f : Fence) (x : Name) := f.position.constrains && decide (f.binding = x)

def permitted (x : Name) : List Fence → Bool
  | [] => true
  | f::fs => !rejects f x && permitted x fs

def Conflict (x : Name) (fs : List Fence) : Prop :=
  ∃ f ∈ fs, f.position.constrains = true ∧ f.binding = x

theorem permitted_iff {x fs} : permitted x fs = true ↔ ¬Conflict x fs := by
  induction fs with
  | nil =>
    constructor
    · rintro _ ⟨f,h,_⟩
      cases h
    · exact fun _ => rfl
  | cons f fs ih =>
    rw [permitted,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨first,rest⟩ ⟨k,h,yes,same⟩
      cases h with
      | head =>
        rw [rejects,yes,decide_eq_true same] at first
        cases first
      | tail _ m => exact rest ⟨_,m,yes,same⟩
    · intro safe
      constructor
      · cases yes : rejects f x with
        | false => rfl
        | true =>
          rw [rejects,Bool.and_eq_true,decide_eq_true_eq] at yes
          exact False.elim (safe ⟨_,.head _,yes⟩)
      · rintro ⟨_,mem,h⟩
        exact safe ⟨_,.tail _ mem,h⟩

def aliases (fs : List Fence) : List Name → List Name
  | [] => []
  | n::ns => if permitted n fs then n :: aliases fs ns else aliases fs ns

theorem aliases_iff {fs ns x} : x ∈ aliases fs ns ↔ x ∈ ns ∧ ¬Conflict x fs := by
  induction ns with
  | nil => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => (nomatch h)⟩
  | cons n ns ih =>
    rw [aliases]
    cases p : permitted n fs with
    | true =>
      rw [ite_eq_left rfl]
      constructor
      · intro mem
        cases mem with
        | head => exact ⟨.head _,permitted_iff.mp p⟩
        | tail _ h =>
          obtain ⟨m,safe⟩ := ih.mp h
          exact ⟨.tail _ m,safe⟩
      · rintro ⟨mem,safe⟩
        cases mem with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih.mpr ⟨h,safe⟩)
    | false =>
      rw [ite_eq_right (by decide)]
      constructor
      · intro mem
        obtain ⟨m,safe⟩ := ih.mp mem
        exact ⟨.tail _ m,safe⟩
      · rintro ⟨mem,safe⟩
        cases mem with
        | head => exact False.elim (by rw [permitted_iff.mpr safe] at p;cases p)
        | tail _ h => exact ih.mpr ⟨h,safe⟩

theorem pattern_blocks (b) (restricts : b.constrains = true) (x : Name) :
    permitted x [⟨b,x⟩] = false := by
  rw [permitted,rejects,restricts,decide_eq_true rfl]
  rfl

theorem simple_passes (x : Name) : permitted x [⟨.simpleCatch,x⟩] = true := rfl

/-- An inactive else-declaration can still install its *own* undefined
binding. This fact is observable separately from the absence of f. -/
def alternate : Form → Bool
  | .bothLeft | .bothRight => true
  | _ => false

def start (home : Home) (form : Form) : State :=
  if alternate form then
    match home with
    | .caller => {locals := {other := some .undef}}
    | .global => {globals := {properties := [(key "_f",.data .undef true true true)]}}
  else {}

theorem prepared {b : Boundary} (h : b.constrains = true) (home form) :
    bindings .absent home true (aliases [⟨b,.f⟩] form.declarations) {} =
      some (start home form) := by
  have m : permitted .alternate [⟨b,.f⟩] = true := by cases b <;> rfl
  have n := pattern_blocks b h .f
  cases form <;> cases home <;>
    simp only [Form.declarations,aliases,n,m,Bool.false_eq_true,ite_false,ite_true] <;> rfl

end JsProof.Test262.AnnexConflict
