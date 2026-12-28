import ObjectArrayFlatVisit

/-!
The width guard is checked before any loop over the captured length.
A separate recursion budget is needed for infinite depth on cyclic
receivers. Exhaustion returns none, never an ECMAScript result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

variable {S : Type}

def frame (o : Ops S) (target width : Nat) (child : Child S) (m : Option Mapper) :
    Child S := fun depth src h pos len =>
  if len ≤ width then
    walk o.callback.base (mapper o src (expand o target child depth) m) src h pos 0 len
  else none

def Frame (o : Ops S) (target width : Nat) (child : ChildRule S) (m : Option Mapper) :
    ChildRule S := fun depth src h pos len out =>
  len ≤ width ∧ Walk o.callback.base (Mapped o src (Expanded o target child depth) m)
    src h pos 0 len out

def descend (o : Ops S) (target width : Nat) : Nat → Child S
  | 0 => fun _ _ _ _ _ => none
  | n+1 => frame o target width (descend o target width n) none

def Descend (o : Ops S) (target width : Nat) : Nat → ChildRule S
  | 0 => fun _ _ _ _ _ _ => False
  | n+1 => Frame o target width (Descend o target width n) none

def into (o : Ops S) (target width fuel : Nat) :=
  frame o target width (descend o target width fuel)

def Into (o : Ops S) (target width fuel : Nat) :=
  Frame o target width (Descend o target width fuel)

variable {o : Ops S} {target src pos len width fuel : Nat} {h : Heap S} {out : Output S}
  {depth : Depth} {child : Child S} {rule : ChildRule S} {m : Option Mapper}

theorem frame_iff
    (recurProof : ∀ {d j t a b r}, child d j t a b = some r ↔ rule d j t a b r) :
    frame o target width child m depth src h pos len = some out ↔
      Frame o target width rule m depth src h pos len out := by
  unfold frame Frame
  by_cases enough : len ≤ width
  · rw [ite_eq_left enough,and_iff_right enough]
    exact walk_iff (mapper_iff (expand_iff recurProof))
  · rw [ite_eq_right enough]
    exact ⟨fun bad => (by cases bad), fun ok => False.elim (enough ok.1)⟩

theorem descend_iff :
    descend o target width fuel depth src h pos len = some out ↔
      Descend o target width fuel depth src h pos len out := by
  induction fuel generalizing depth src h pos len out with
  | zero => exact ⟨fun bad => (by cases bad),fun bad => False.elim bad⟩
  | succ n ih =>
    rw [descend,Descend]
    exact frame_iff (fun {_ _ _ _ _ _} => ih)

theorem into_iff :
    into o target width fuel m depth src h pos len = some out ↔
      Into o target width fuel m depth src h pos len out :=
  frame_iff descend_iff

theorem over_width (tooWide : width < len) :
    into o target width fuel m depth src h pos len = none :=
  ite_eq_right (Nat.not_le_of_lt tooWide)

theorem empty (o : Ops S) (target width fuel src pos : Nat) (m : Option Mapper) (d : Depth)
    (h : Heap S) :
    into o target width fuel m d src h pos 0 = some (.normal pos,h) :=
  by rw [into,frame,ite_eq_left (Nat.zero_le width)];rfl

end JsProof.Objects.ArrayFlat
