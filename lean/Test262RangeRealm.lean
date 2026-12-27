import ObjectArrayRange
import Test262EditSplit

/-! Extend a pristine array realm with seven callable intrinsic slots.
Copying methods create ordinary fresh arrays, bypassing receiver species. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.RangeScripts
open Objects ArrayRange

abbrev V := Objects.Value
abbrev Realm := SearchEffects.Realm
abbrev State := SearchEffects.State

def name : Method → String
  | .atIndex => "at"
  | .copyWithin => "copyWithin"
  | .fill => "fill"
  | .reverse => "reverse"
  | .toReversed => "toReversed"
  | .toSpliced => "toSpliced"
  | .withIndex => "with"

def arity : Method → Nat
  | .atIndex | .fill => 1
  | .reverse | .toReversed => 0
  | .copyWithin | .toSpliced | .withIndex => 2

def key (m : Method) := Key.string (Assignments.ascii (name m))

def offset : Method → Nat
  | .atIndex => 0
  | .copyWithin => 1
  | .fill => 2
  | .reverse => 3
  | .toReversed => 4
  | .toSpliced => 5
  | .withIndex => 6

def slot (m : Method) : ObjectId := SearchEffects.initial.nodes.length + offset m

def addMethod (h : Realm) (m : Method) : Realm :=
  let (i,t) := h.allocate (CallbackScripts.routine (arity m))
  let a := (t.node ArrayScripts.arrayProto).getD {}
  t.setNode ArrayScripts.arrayProto (a.put (key m) (.data (.object i) true false true))

def initial : Realm :=
  [.atIndex,.copyWithin,.fill,.reverse,.toReversed,.toSpliced,.withIndex].foldl
    addMethod SearchEffects.initial

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",name m] ⟨["Array","prototype"],name m,name m,arity m⟩ := by
  cases m <;> rfl

set_option maxHeartbeats 1400000 in
theorem installed (m : Method) :
    search initial ArrayScripts.arrayProto (key m) 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object (slot m)) true false true⟩) ∧
    initial.node (slot m) = some (CallbackScripts.routine (arity m)) := by
  cases m <;> exact ⟨rfl,rfl⟩

def rangeError (h : Realm) : V × Realm :=
  let (id,t) := h.allocate SearchScripts.plain
  (.object id,{t with extra := {t.extra with errors := (id,.rangeError) :: t.extra.errors}})

def ops : Ops State :=
  ⟨EditScripts.ops,(fun h n => CallbackScripts.allocate h 0 n),rangeError⟩

theorem out_of_range (h : Realm) :
    (Completion.throwValue (ops.rangeError h).1,(ops.rangeError h).2) =
    SearchEffects.raised (α := Unit) h .rangeError := rfl

theorem fresh_array (h : Realm) {n : Nat} (small : n ≤ Arrays.maxLength) :
    ∃ t, ops.fresh h n = some (.normal h.nodes.length,t) ∧
      t.node h.nodes.length = some (Arrays.build (some ArrayScripts.arrayProto) n []) := by
  change ∃ t, CallbackScripts.allocate h 0 n = some (.normal h.nodes.length,t) ∧
    t.node h.nodes.length = some (Arrays.build (some ArrayScripts.arrayProto) n [])
  unfold CallbackScripts.allocate
  rw [ite_eq_left small]
  refine ⟨_,rfl,?_⟩
  exact h.node_allocate (Arrays.build (some ArrayScripts.arrayProto) n [])

theorem too_large (h : Realm) {n : Nat} (big : Arrays.maxLength < n) :
    ops.fresh h n = some (SearchEffects.raised h .rangeError) :=
  ite_eq_right (Nat.not_le.mpr big)

end JsProof.Test262.RangeScripts
