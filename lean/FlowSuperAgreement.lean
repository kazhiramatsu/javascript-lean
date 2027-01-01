import FlowSuperAccess
import ObjectDeleteSuper

/-! Agreement with the Test262 reference and delete operators. The
index can be effectful. Agreement is required only at its input world,
not on unrelated machines or frames. No property conversion or getter
is assumed to succeed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Super.Agreement
open Objects (Object)
open Objects.Compound.Property (Expression)
open Objects.Prototypes (encode)

variable {sys : Machine} {s u t : World} {h : Heap} {m : Module} {home : Nat}
  {e rhs : Expr} {code right : Expression Slots} {raw base v self : Val} {o : Object}

/-- Project normal results onto the shared object heap. The converse
requires an execution of the actual Flow expression. -/
def Matches (sys : Machine) (m : Module) (s : World) (e : Expr) (code : Expression Slots) : Prop :=
  ∀ x h, code s.heap = some (.normal x,h) ↔
    ∃ t, Runs sys (eval m e) s (.ok x) t ∧ t.heap = h

def constant (v : Val) : Expression Slots := fun h => some (.normal v,h)

theorem literal (v : Val) : Matches sys m s (.lit v) (constant v) := by
  intro x h
  constructor
  · intro eq
    cases eq
    exact ⟨s,.done,rfl⟩
  · rintro ⟨t,ran,rfl⟩
    change Runs sys (.done (.ok v : Reply)) s (.ok x) t at ran
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
    cases eq
    rfl

theorem resolved (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self)) (index : Matches sys m s e code) :
    Objects.Assignment.Super.resolve home code s.heap = some (.normal (base,raw),h) ↔
      ∃ t, Runs sys (evaluate m (.superGet e)) s
        (.ok (.ref (.inherited base raw self))) t ∧ t.heap = h := by
  rw [Objects.Assignment.Super.resolved]
  constructor
  · rintro ⟨key,o,step,node,eq⟩
    obtain ⟨t,ran,rfl⟩ := (index key h).mp step
    cases eq
    exact ⟨t,reference bound ready ran node,rfl⟩
  · rintro ⟨t,ran,rfl⟩
    rcases (reference_iff bound ready).mp ran with ⟨_,_,bad⟩ | ⟨x,w,step,o,node,eq,rfl⟩
    · cases bad
    · cases eq
      exact ⟨_,_,(index _ _).mpr ⟨_,step,rfl⟩,node,rfl⟩

theorem delete_reference {E : Type} (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self))
    (index : Matches sys m s e code) :
    Objects.Deletion.superRef (E := E) home (constant self) code s.heap =
        some (.normal (.inherited base raw self),h) ↔
      ∃ t, Runs sys (evaluate m (.superGet e)) s
        (.ok (.ref (.inherited base raw self))) t ∧ t.heap = h := by
  rw [Objects.Deletion.normal_super, ← resolved bound ready index, Objects.Assignment.Super.resolved]
  constructor
  · rintro ⟨mid,o,first,step,node,rfl⟩
    cases first
    exact ⟨_,_,step,node,rfl⟩
  · rintro ⟨key,o,step,node,eq⟩
    cases eq
    exact ⟨_,_,rfl,step,node,rfl⟩

theorem deleted {E : Type} (hooks : Objects.Deletion.Hooks Slots E)
    (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self)) (index : Matches sys m s e code)
    (key : Runs sys (eval m e) s (.ok raw) t) (node : t.heap.node home = some o) :
    Runs sys (eval m (.delete (.superGet e))) s (.error .referenceError) t ∧
      Objects.Deletion.run hooks true (Objects.Deletion.superRef home (constant self) code) s.heap =
        some (.throwValue (hooks.referenceError t.heap).1,(hooks.referenceError t.heap).2) :=
  ⟨deletion bound ready key node,
    Objects.Deletion.before_conversion rfl ((index _ _).mpr ⟨_,key,rfl⟩) node⟩

theorem null_base (hooks : Objects.Compound.Property.Hooks Slots)
    (bound : hasHome s.frames home)
    (ready : Env.current s = some (.ok self)) (index : Matches sys m s e code)
    (key : Runs sys (eval m e) s (.ok raw) u) (node : u.heap.node home = some o)
    (root : o.prototype = none) (value : Matches sys m u rhs right)
    (ran : Runs sys (eval m rhs) u (.ok v) t) :
    Runs sys (eval m (.assign (.superGet e) rhs)) s (.error .typeError) t ∧
      Objects.Assignment.run (Objects.Assignment.Super.actions hooks home self code right) s.heap =
        some (.typeError,t.heap) :=
  ⟨null_assignment bound ready key node root ran,
    Objects.Assignment.Super.null_after_rhs ((index _ _).mpr ⟨_,key,rfl⟩) node root
      ((value _ _).mpr ⟨_,ran,rfl⟩)⟩

theorem uninitialized {E : Type} (hooks : Objects.Deletion.Hooks Slots E)
    (early : Env.current s = some (.error .referenceError))
    (failed : right s.heap = some (.throwValue v,h)) :
    Runs sys (eval m (.delete (.superGet e))) s (.error .referenceError) s ∧
      Objects.Deletion.run hooks true (Objects.Deletion.superRef home right code) s.heap =
        some (.throwValue v,h) :=
  ⟨delete_uninitialized early,Objects.Deletion.uninitialized failed⟩

end JsProof.Flow.Super.Agreement
