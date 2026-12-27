import Test262ForOfAssignObject
import Test262ForOfScopeCell

/-!
The successful fixtures use singleton arrays. One head write is
visible either in the body or immediately after exhaustion. Calling
next a second time yields done, without a close.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
/-- Parentheses and identifier escapes affect syntax, but leave a
mutable binding reference. Member access creates a property reference. -/
inductive Target where
  | name
  | field (old : Option Atom) (label : Field)
  deriving Lean.ToExpr

def assign (lhs : Target) (x : Atom) : Option Atom :=
  match lhs with
  | .name =>
    let memory : Lexical.Memory := { outside := .initialized .undef }
    match Lexical.load (memory.outerWrite x) Lexical.globals with
    | some (.normal v) => some v
    | _ => none
  | .field old label => fieldWrite old label x

theorem assigned (lhs x) : assign lhs x = some x := by
  cases lhs with
  | name => rfl
  | field => exact field_exact ..

structure Single where
  pulled : Bool := false
  result : Option Atom := none
  visits : Nat := 0
  deriving DecidableEq

def single (lhs : Target) (x : Scalar) (counted : Bool) : Engine Single :=
  { pull := fun s => if s.pulled then (.done,s) else (.item x,{ s with pulled := true })
    body := fun v s =>
      let result := assign lhs (.primitive v.datum)
      let exit := if counted then Exit.normal (some (.num (s.visits+1))) else blank
      (exit,{ s with result,visits := s.visits+1 })
    cleanup := ⟨fun s => (.absent,s),fun s => (.primitive,s)⟩ }

def complete (x : Scalar) (counted : Bool) : Final Single :=
  let value : Scalar := if counted then .num 1 else .undef
  ⟨.exhausted,.normal (some value),⟨true,some (.primitive x.datum),1⟩⟩

def success (lhs : Target) (x : Scalar) (counted : Bool) :=
  pump (single lhs x counted) [] 2 .undef {}

theorem single_exact (lhs : Target) (x : Scalar) (counted : Bool) :
    Execution (single lhs x counted) [] 2 .undef {} (complete x counted) := by
  let active : Single := ⟨true,some (.primitive x.datum),1⟩
  have write := assigned lhs (.primitive x.datum)
  cases counted with
  | false =>
    refine Execution.more (w := .undef) (t := active) ?_ (.halt rfl)
    change Progress.more _ (Single.mk true (assign lhs (.primitive x.datum)) 1) = _
    rw [write] <;> rfl
  | true =>
    refine Execution.more (w := .num 1) (t := active) ?_ (.halt rfl)
    change Progress.more _ (Single.mk true (assign lhs (.primitive x.datum)) 1) = _
    rw [write] <;> rfl

theorem success_exact (lhs x counted) : success lhs x counted = some (complete x counted) :=
  (single_exact lhs x counted).replay (Nat.le_refl _)

end JsProof.Test262.ForOf.Target
