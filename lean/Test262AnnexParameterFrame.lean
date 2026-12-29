import Test262AnnexParameterSlots

/-!
ECMA-262 edition 16 FunctionDeclarationInstantiation and Annex B.3.2. A lexical declaration shadows the variable environment. A formal parameter excludes the legacy copy, including when its default expression has a separate environment. A fresh function-scoped variable starts writable and undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

/-- The expression form makes its parameter environment distinct from
the variable environment. A simple parameter belongs to the latter. -/
inductive Origin where
  | scriptLet (n : Nat)
  | localLet (n : Nat)
  | formal (actual : Option Nat)
  | optional (fallback : Nat) (actual : Option Nat)
  | writable (assigned : Nat)
  deriving Lean.ToExpr

def argument (actual : Option Nat) := (actual.map num).getD .undef

def Origin.home : Origin → Home
  | .scriptLet _ => .global
  | _ => .caller

def Origin.path : Origin → List Layer
  | .scriptLet _ | .localLet _ => [.block .f]
  | .formal _ | .optional .. => [.parameter .f]
  | .writable _ => []

def Origin.first : Origin → V
  | .scriptLet n | .localLet n => num n
  | .formal actual => argument actual
  | .optional fallback actual => num (actual.getD fallback)
  | .writable _ => .undef

def Origin.second : Origin → V
  | .writable n => num n
  | x => x.first

def Origin.slot : Origin → String
  | .writable _ => "changed"
  | _ => "after"

def Origin.slots : Origin → List String
  | .scriptLet _ => []
  | o => ["init",o.slot]

def Origin.localEntry : Origin → Option V
  | .formal actual => some (argument actual)
  | _ => none

def Origin.lexical : Origin → Option V
  | .scriptLet n | .localLet n => some (num n)
  | _ => none

def Origin.outerParam : Origin → Option V
  | .optional fallback actual => some (num (actual.getD fallback))
  | _ => none

def load (o : Origin) (s : State) : Option V :=
  o.lexical.or ((get s o.home .f).or o.outerParam)

def seed (o : Origin) : Option State := do
  let g ← declare o.slots {}
  pure {globals := g,locals := {main := o.localEntry}}

def initial : Origin → Option V
  | .writable _ => some .undef
  | o => o.localEntry

theorem allowed_iff (o : Origin) : Eligible o.path .f ↔ ∃ n, o = .writable n := by
  cases o <;>
    first
    | exact ⟨fun h => False.elim (h _ (.head _) rfl),fun ⟨_,h⟩ => nomatch h⟩
    | exact ⟨fun _ => ⟨_,rfl⟩,fun _ _ h => nomatch h⟩

theorem initial_seed (setup : seed o = some s) :
    Cell o.home .f s o.localEntry ∧ s.checked = 0 := by
  cases o <;> cases setup <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem slot_seed (setup : seed o = some s) (wrapper : o.home = .caller) :
    Slot s "init" .undef ∧ Slot s o.slot .undef := by
  cases o with
  | scriptLet => cases wrapper
  | _ => cases setup; exact ⟨rfl,rfl⟩

theorem initial_cell (setup : seed o = some s)
    (ready : AnnexEval.Aliases .absent o.home false (names o.path form) s t) :
    Cell o.home .f t (initial o) := by
  have h := (initial_seed setup).1
  by_cases flag : AnnexBarrier.eligible o.path .f = true
  · have free := AnnexBarrier.eligible_iff.mp flag
    obtain ⟨_,rfl⟩ := (allowed_iff o).mp free
    have cell := AnnexBarrier.Cell.initialized h ready
    rw [ite_eq_left (AnnexBarrier.main_iff.mpr free)] at cell
    exact cell
  · have free : ¬ Eligible o.path .f := fun h => flag (AnnexBarrier.eligible_iff.mpr h)
    have start : initial o = o.localEntry := by
      cases o <;> first | rfl | exact False.elim (free ((allowed_iff _).mpr ⟨_,rfl⟩))
    rw [start]
    cases localValue : o.localEntry with
    | none =>
      rw [localValue] at h
      have cell := h.initialized ready
      rw [ite_eq_right (fun hit => free (AnnexBarrier.main_iff.mp hit))] at cell
      exact cell
    | some v => rw [localValue] at h; exact h.stable ready

theorem first_read (initialCell : Cell o.home .f t (initial o)) : load o t = some o.first := by
  rw [load,initialCell.read]
  cases o <;> rfl

theorem setup_slots (setup : seed o = some s)
    (ready : AnnexEval.Aliases .absent o.home false (names o.path form) s t)
    (wrapper : o.home = .caller) : Slot t "init" .undef ∧ Slot t o.slot .undef := by
  obtain ⟨a,b⟩ := slot_seed setup wrapper
  exact ⟨a.aliases ready (by intro x;cases x <;> decide),
    b.aliases ready (by intro x;cases o <;> cases x <;> first
      | change key "after" ≠ _;decide
      | change key "changed" ≠ _;decide)⟩

end JsProof.Test262.AnnexParameter
