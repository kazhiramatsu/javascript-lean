import ObjectArrayFlatInto

/-!
A derivation is stable under independent increases to the width and
nesting budgets. Hence two successful searches agree even if their
budgets are incomparable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

variable {S : Type} {o : Ops S} {target src i pos len width width' fuel fuel' : Nat}
  {h : Heap S} {out : Output S} {v : Value}
  {depth : Depth} {child next : ChildRule S} {m : Option Mapper}
def Extends (child next : ChildRule S) :=
  ∀ {depth src h pos len out}, child depth src h pos len out → next depth src h pos len out

theorem then_mono {A B : Type} {start : Option (Outcome S A)}
    {first second : A → Heap S → Outcome S B → Prop} {out : Outcome S B}
    (step : ∀ {a h r}, first a h r → second a h r)
    (proof : Outcome.Then start first out) : Outcome.Then start second out := by
  cases proof with
  | normal got tail => exact .normal got (step tail)
  | typeError got => exact .typeError got
  | thrown got => exact .thrown got

theorem expand_mono (larger : Extends child next)
    (hit : Expanded o target child depth h pos i v out) :
    Expanded o target next depth h pos i v out := by
  unfold Expanded at hit ⊢
  cases eq : depth.inner with
  | none => rw [eq] at hit;exact hit
  | some d =>
    rw [eq] at hit
    cases v with
    | object item =>
      refine then_mono ?_ hit
      intro yes t r handled
      cases yes with
      | false => exact handled
      | true => exact then_mono (fun tail => larger tail) handled
    | _ => exact hit

theorem mapped_mono {f g : Rule S}
    (after : ∀ {h pos i v r}, f h pos i v r → g h pos i v r)
    (hit : Mapped o src f m h pos i v out) :
    Mapped o src g m h pos i v out := by
  cases m with
  | none => exact after hit
  | some => exact then_mono (fun tail => after tail) hit

theorem frame_mono (bound : width ≤ width') (larger : Extends child next) :
    Extends (Frame o target width child m) (Frame o target width' next m) := by
  intro d j u start n r proof
  exact ⟨Nat.le_trans proof.1 bound,
    proof.2.transport (mapped_mono (expand_mono larger))⟩

theorem descend_mono (bound : width ≤ width') (more : fuel ≤ fuel') :
    Extends (Descend o target width fuel) (Descend o target width' fuel') := by
  induction fuel generalizing fuel' with
  | zero => exact fun impossible => False.elim impossible
  | succ n ih =>
    cases fuel' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ more)
    | succ k =>
      rw [Descend,Descend]
      exact frame_mono bound (ih (Nat.le_of_succ_le_succ more))

theorem into_mono (bound : width ≤ width') (more : fuel ≤ fuel') :
    Extends (Into o target width fuel m) (Into o target width' fuel' m) :=
  frame_mono bound (descend_mono bound more)

theorem stable (hit : into o target width fuel m depth src h pos len = some out)
    (bound : width ≤ width') (more : fuel ≤ fuel') :
    into o target width' fuel' m depth src h pos len = some out :=
  into_iff.mpr (into_mono bound more (into_iff.mp hit))

theorem unique {other : Output S}
    (a : Into o target width fuel m depth src h pos len out)
    (b : Into o target width' fuel' m depth src h pos len other) : out = other := by
  have left := into_iff.mpr (into_mono (Nat.le_add_right width width')
    (Nat.le_add_right fuel fuel') a)
  have right := into_iff.mpr (into_mono (Nat.le_add_left width' width)
    (Nat.le_add_left fuel' fuel) b)
  exact Option.some.inj (left.symm.trans right)

end JsProof.Objects.ArrayFlat
