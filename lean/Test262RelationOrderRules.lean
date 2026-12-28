import ObjectHasInstanceWalk
import ObjectRules

/-!
ECMA-262 (2025) §§13.10.1–2. The left operand is a value held across a potentially effectful handler lookup. Membership checks descriptors even for data properties containing undefined or accessors, without invoking Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects
abbrev V := Objects.Value

/-- A closed object model supplies Get and, for a callable @@hasInstance
    result, Call followed by ToBoolean. Opaque failures remain unsupported. -/
structure InstanceOps (S : Type) where
  ordinary : HasInstance.Ops S
  handler : Heap S → ObjectId → Option (Outcome S V)
  invoke : Heap S → ObjectId → ObjectId → V → Option (Outcome S Bool)

namespace InstanceOps
variable {S : Type}

def fallback (ops : InstanceOps S) (h : Heap S) (i : ObjectId) (arg : V) :=
  if ops.ordinary.callable h i then HasInstance.run ops.ordinary h (.object i) arg
  else some (.typeError,h)

def after (ops : InstanceOps S) (i : ObjectId) (arg : V) :
    Outcome S V → Option (Outcome S Bool)
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue v,h) => some (.throwValue v,h)
  | (.normal (.primitive .undef),h) | (.normal (.primitive .null),h) => ops.fallback h i arg
  | (.normal (.object fn),h) =>
    if ops.ordinary.callable h fn then ops.invoke h fn i arg else some (.typeError,h)
  | (.normal _,h) => some (.typeError,h)

def run (ops : InstanceOps S) (h : Heap S) (left : V) : V → Option (Outcome S Bool)
  | .object i => (ops.handler h i).bind (ops.after i left)
  | _ => some (.typeError,h)

def Applied (ops : InstanceOps S) (h : Heap S) (left right : V) (out : Outcome S Bool) : Prop :=
  match right with
  | .object i => ∃ step, ops.handler h i = some step ∧ ops.after i left step = some out
  | _ => out = (.typeError,h)

variable {ops : InstanceOps S} {h t : Heap S} {left right : V} {out : Outcome S Bool}
  {i fn : ObjectId}

theorem run_iff : ops.run h left right = some out ↔ ops.Applied h left right out := by
  cases right with
  | object => exact Assign.bind_some_iff
  | _ =>
    constructor
    · intro hit; cases hit; rfl
    · intro hit; cases hit; rfl

theorem get_abrupt {e} (thrown : ops.handler h i = some (.throwValue e,t)) :
    ops.run h left (.object i) = some (.throwValue e,t) := by
  rw [run,thrown]; rfl

theorem forwarded (got : ops.handler h i = some (.normal (.object fn),t))
    (valid : ops.ordinary.callable t fn = true) :
    ops.run h left (.object i) = ops.invoke t fn i left := by
  rw [run,got]
  change ops.after i left (.normal (.object fn),t) = _
  simp only [after,valid,ite_true]

theorem noncallable (got : ops.handler h i = some (.normal (.object fn),t))
    (invalid : ops.ordinary.callable t fn = false) :
    ops.run h left (.object i) = some (.typeError,t) := by
  rw [run,got]
  change ops.after i left (.normal (.object fn),t) = _
  simp only [after,invalid,Bool.false_eq_true,ite_false]

theorem absent (got : ops.handler h i = some (.normal .undef,t))
    (callable : ops.ordinary.callable t i = true) :
    ops.run h left (.object i) = some out ↔ HasInstance.ResultOf ops.ordinary t (.object i) left out := by
  rw [run,got]
  change ops.fallback t i left = some out ↔ _
  rw [fallback,ite_eq_left callable]
  exact HasInstance.run_iff
end InstanceOps

namespace Member
variable {S : Type}

/-- The conversion supplied here is for primitive keys only. Non-objects
    fail before conversion, including when conversion would be unsupported. -/
def run (keyOf : V → Option Key) (h : Heap S) (left : V) :
    V → Option (Outcome S Bool)
  | .object i => do
    let key ← keyOf left
    let hit ← search h i key h.nodes.length
    pure (.normal hit.isSome,h)
  | _ => some (.typeError,h)

def Applied (keyOf : V → Option Key) (h : Heap S) (left right : V)
    (out : Outcome S Bool) : Prop :=
  match right with
  | .object i => ∃ key hit, keyOf left = some key ∧ Search h i key h.nodes.length hit ∧
      out = (.normal hit.isSome,h)
  | _ => out = (.typeError,h)

variable {keyOf : V → Option Key} {h : Heap S} {left right : V} {out : Outcome S Bool}

theorem run_iff : run keyOf h left right = some out ↔ Applied keyOf h left right out := by
  cases right with
  | object i =>
    constructor
    · intro ok
      obtain ⟨key,k,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨hit,m,eq⟩ := Assign.bind_some_iff.mp tail
      cases eq
      exact ⟨key,hit,k,search_iff.mpr m,rfl⟩
    · rintro ⟨key,hit,k,m,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨key,k,Assign.bind_some_iff.mpr ⟨hit,m.run,rfl⟩⟩
  | _ =>
    constructor
    · intro hit; cases hit; rfl
    · intro hit; cases hit; rfl

theorem presence {i} {k} {o : Object} {d} (name : keyOf left = some k)
    (atBase : h.node i = some o) (owns : o.own k = some d) :
    run keyOf h left (.object i) = some (.normal true,h) := by
  apply run_iff.mpr
  refine ⟨k,some ⟨i,d⟩,name,?_,rfl⟩
  have pos := Heap.node_lt atBase
  cases size : h.nodes.length with
  | zero => rw [size] at pos; exact False.elim (Nat.not_lt_zero _ pos)
  | succ => apply search_iff.mpr; simp only [search,atBase,owns]

theorem nonobject {v : Datum} :
    run keyOf h left (.primitive v) = some (.typeError,h) := rfl

end Member

end JsProof.Test262.RelationOrder
