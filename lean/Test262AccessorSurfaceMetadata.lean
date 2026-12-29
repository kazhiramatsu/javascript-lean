import Test262AccessorSurfaceGetter

/-! Name and length probes execute on the function object reached
through the descriptor record or through the symbol property. The
Date symbol method has a non-writable, configurable holder property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AccessorSurface
open Objects
open Assignments (ascii)

inductive Field where
  | name | length
  deriving Repr, Lean.ToExpr

def Field.key : Field → Key
  | .name => .string (ascii "name")
  | .length => .string (ascii "length")

def Field.site (s : Slot) : Field → Properties.Site
  | .name => s.site .name
  | .length => s.site .length

def Acquired (s : Slot) (h : Heap Unit) : Prop :=
  (s.getter = true ∧ ∃ j, Snapshot s h j) ∨
  (s.getter = false ∧ h = initial s ∧ ∀ call,
    Get call h 1 s.key (.object 1) 1 (.normal (.object 2),h))

theorem acquired (s : Slot) : ∃ h, Acquired s h ∧ h.node 2 = some s.function := by
  cases g : s.getter with
  | true =>
    obtain ⟨h,j,snap⟩ := snapshot g
    exact ⟨h,.inl ⟨g,j,snap⟩,snap.method⟩
  | false => exact ⟨initial s,.inr ⟨g,rfl,method g⟩,rfl⟩

theorem fields (s : Slot) (f : Field) :
    s.function.own f.key = some ((f.site s).descriptor 2) ∧
    (f.site s).entry.length ≤ 2^53 ∧ (f.site s).writable = false := by
  cases f <;> refine ⟨rfl,?_,rfl⟩ <;> cases s <;> decide

def Tested (s : Slot) (f : Field) : Prop :=
  ∃ h, Acquired s h ∧ h.node 2 = some s.function ∧
    ∀ call, ∃ final, Properties.Probed call h 2 f.key ((f.site s).original 2)
      (f.site s).trial false final

theorem metadata (s : Slot) (f : Field) : Tested s f := by
  obtain ⟨h,link,node⟩ := acquired s
  obtain ⟨own,bound,fixed⟩ := fields s f
  unfold Properties.Site.descriptor at own
  rw [fixed] at own
  exact ⟨h,link,node,fun call => Properties.probed call node own ((f.site s).distinct 2 bound)⟩

theorem date_method (call : Calls Unit) :
    ∃ t, Properties.Probed call (initial .toPrimitive) 1 Slot.toPrimitive.key (.object 2)
      trial false t := by
  obtain ⟨node,own⟩ := installed .toPrimitive
  rw [ordinary_symbol] at own
  exact Properties.probed call node own (by intro eq; cases eq)

end JsProof.Test262.AccessorSurface
