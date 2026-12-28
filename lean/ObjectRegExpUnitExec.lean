import ObjectRegExpUnitArray

/-! ECMA-262 (2025) §22.2.7.2 for a single non-Unicode input unit.
Every execution first reads and converts lastIndex, even when flags
later force the starting position to zero. A miss resets the index
only under g or y. All mandatory writes are strict. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnit
open Values (Text Number)
open RegExpExec (lastKey)
open Outcome (after Follows)
open ArraySearch (limit)

structure Code where
  atom : Atom
  global : Bool
  sticky : Bool
  deriving Lean.ToExpr, Repr, DecidableEq

def Code.stateful (c : Code) := c.global || c.sticky

def Code.start (c : Code) (n : Number) :=
  if c.stateful then ArraySearch.toLength (ArraySearch.truncate n) else 0

def Code.seek (c : Code) (s : Text) (n : Number) :=
  search c.atom.accept c.sticky (c.start n) s

def Code.Selected (c : Code) (s : Text) (n : Number) : Position → Prop
  | none => ∀ i u, ¬ Hit c.atom.accept c.sticky s (c.start n) i u
  | some (i,u) => Hit c.atom.accept c.sticky s (c.start n) i u

theorem seek_iff {c : Code} : c.seek s n = pos ↔ Code.Selected c s n pos := by
  cases pos with
  | none => exact miss_iff
  | some pair => cases pair;exact hit_iff

def last : Position → Nat
  | none => 0
  | some (i,_) => i+1

theorem bounded (hit : Code.Selected c s n pos) : last pos ≤ s.length := by
  cases pos with
  | none => exact Nat.zero_le _
  | some pair =>
    obtain ⟨i,u⟩ := pair
    exact hit.1.atIndex.bound

theorem exact_last (hit : Code.Selected c s n pos) (small : s.length ≤ limit) :
    ArraySearch.truncate (.ofNat (last pos)) = .natural (last pos) :=
  ArraySearch.trunc_nat (Nat.le_trans (Nat.le_trans (bounded hit) small) (by decide))

structure Ops (S : Type) where
  strings : Strings.Ops S
  getter : Calls S
  setter : Calls S
  fuel : Nat
  arrayPrototype : ObjectId

variable {S : Type}

def update (ops : Ops S) (c : Code) (s : Text) (i : ObjectId) (pos : Position) (h : Heap S) :=
  if c.stateful then
    after (Objects.set ops.setter h i lastKey (.primitive (.number (.ofNat (last pos))))
      (.object i) ops.fuel) fun yes t =>
        some (if yes then materialize ops.arrayPrototype s pos t else (.typeError,t))
  else some (materialize ops.arrayPrototype s pos h)

def Updated (ops : Ops S) (c : Code) (s : Text) (i : ObjectId) (pos : Position) (h : Heap S)
    (out : Outcome S Answer) :=
  if c.stateful then
    Follows (Objects.Set ops.setter h i lastKey (.primitive (.number (.ofNat (last pos))))
      (.object i) ops.fuel)
      (fun yes t result => if yes then Materialized ops.arrayPrototype s t pos result
        else (Completion.typeError,t) = result) out
  else Materialized ops.arrayPrototype s h pos out

def run (ops : Ops S) (c : Code) (h : Heap S) (i : ObjectId) (s : Text) :=
  after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
    after (Strings.toNumber ops.strings t v) fun n u => update ops c s i (c.seek s n) u

def Executed (ops : Ops S) (c : Code) (h : Heap S) (i : ObjectId) (s : Text) :=
  Follows (Get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
    Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
      fun n u out => ∃ pos, c.Selected s n pos ∧ Updated ops c s i pos u out

variable {ops : Ops S} {c : Code} {s : Text} {h : Heap S} {i : ObjectId}

theorem update_iff : update ops c s i pos h = some out ↔ Updated ops c s i pos h out := by
  rw [update,Updated]
  split
  · apply Outcome.after_iff (fun _ => set_iff.symm)
    intro yes t
    cases yes with
    | false => exact ⟨Option.some.inj,congrArg some⟩
    | true => exact ⟨fun ok => materialize_iff.mp (Option.some.inj ok),
        fun ok => congrArg some (materialize_iff.mpr ok)⟩
  · exact ⟨fun ok => materialize_iff.mp (Option.some.inj ok),
      fun ok => congrArg some (materialize_iff.mpr ok)⟩

theorem run_iff : run ops c h i s = some out ↔ Executed ops c h i s out := by
  refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun n u => ?_
  constructor
  · exact fun ok => ⟨_,seek_iff.mp rfl,update_iff.mp ok⟩
  · rintro ⟨pos,selected,finish⟩
    rw [seek_iff.mpr selected]
    exact update_iff.mpr finish

theorem unique (a : Executed ops c h i s x) (b : Executed ops c h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem reset (state : c.stateful = true)
    (set : Objects.Set ops.setter h i lastKey (.primitive (.number .posZero)) (.object i)
      ops.fuel (.normal true,t)) (s : Text) :
    Updated ops c s i none h (.normal none,t) := by
  rw [Updated,ite_eq_left state]
  exact .normal set (Materialized.absent)

theorem readonly (state : c.stateful = true)
    (set : Objects.Set ops.setter h i lastKey (.primitive (.number (.ofNat (last pos))))
      (.object i) ops.fuel (.normal false,t)) (s : Text) :
    Updated ops c s i pos h (.typeError,t) := by
  rw [Updated,ite_eq_left state]
  exact .normal set rfl

theorem ignored (off : c.stateful = false) (n : Number) :
    c.start n = 0 ∧ (Updated ops c s i pos h out ↔
      Materialized ops.arrayPrototype s h pos out) := by
  rw [Code.start,Updated,off];exact ⟨rfl,Iff.rfl⟩

end JsProof.Objects.RegExpUnit
