import ObjectArrayFlatFuel

/-!
Successful flattening never moves its target cursor backwards and never
writes beyond the maximum safe target index. This counts actual writes,
including zero for a hole or a completely empty nested array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

variable {S : Type} {o : Ops S} {target src i pos len width width' fuel fuel' : Nat}
  {h : Heap S} {out : Output S} {v : Value}
  {depth : Depth} {child next : ChildRule S} {m : Option Mapper}
def Advances (r : Rule S) :=
  ∀ {h pos i v j t}, pos ≤ ArraySearch.limit → r h pos i v (.normal j,t) →
    pos ≤ j ∧ j ≤ ArraySearch.limit

def Grows (r : ChildRule S) :=
  ∀ {d src h start len j t}, start ≤ ArraySearch.limit → r d src h start len (.normal j,t) →
    start ≤ j ∧ j ≤ ArraySearch.limit

theorem placed_one {j : Nat} {t : Heap S}
    (ok : Placed o target h pos i v (.normal j,t)) :
    pos < ArraySearch.limit ∧ j = pos+1 ∧ o.callback.create h target pos v = some (.normal (),t) := by
  unfold Placed at ok
  split at ok
  next fits =>
    obtain ⟨⟨result,_⟩,wrote,eq⟩ := ok
    cases result with
    | normal a => cases a;cases eq;exact ⟨fits,rfl,wrote⟩
    | _ => cases eq
  next => cases ok

theorem place_advances : Advances (Placed o target) := by
  intro h pos i x j t _ ok
  obtain ⟨fits,rfl,_⟩ := placed_one ok
  exact ⟨Nat.le_succ _,fits⟩

theorem expanded_advances (recursive : Grows child) :
    Advances (Expanded o target child depth) := by
  intro h pos i v j t bound ok
  unfold Expanded at ok
  cases eq : depth.inner with
  | none => rw [eq] at ok;exact place_advances (i:=i) bound ok
  | some d =>
    rw [eq] at ok
    cases v with
    | object item =>
      cases ok with
      | @normal yes _ _ _ step =>
        cases yes with
        | false => exact place_advances (i:=i) bound step
        | true =>
          cases step with
          | normal _ proof => exact recursive bound proof
    | _ => exact place_advances (i:=i) bound ok

theorem mapped_advances {r : Rule S} (step : Advances r) :
    Advances (Mapped o src r m) := by
  intro h pos i v j t bound ok
  cases m with
  | none => exact step bound ok
  | some =>
    cases ok with
    | normal _ proof => exact step bound proof

theorem walk_advances {base : ArraySearch.Ops S} {r : Rule S} {j : Nat} {t : Heap S}
    (step : Advances r) (start : pos ≤ ArraySearch.limit)
    (ok : Walk base r src h pos i len (.normal j,t)) : pos ≤ j ∧ j ≤ ArraySearch.limit := by
  induction len generalizing h pos i with
  | zero => cases ok;exact ⟨Nat.le_refl _,start⟩
  | succ n ih =>
    cases ok with
    | hole _ tail => exact ih start tail
    | more _ moved tail =>
      obtain ⟨a,b⟩ := step start moved
      obtain ⟨c,d⟩ := ih b tail
      exact ⟨Nat.le_trans a c,d⟩

theorem frame_grows (recursive : Grows child) : Grows (Frame o target width child m) := by
  intro d src h start len j t bound ok
  exact walk_advances (mapped_advances (expanded_advances recursive)) bound ok.2

theorem descend_grows : Grows (Descend o target width fuel) := by
  induction fuel with
  | zero => exact fun _ no => False.elim no
  | succ n ih => rw [Descend];exact frame_grows ih

theorem into_grows : Grows (Into o target width fuel m) := frame_grows descend_grows

theorem zero_depth (o : Ops S) (target : Nat) (recurse : Child S) :
    expand o target recurse (.finite 0) = place o target := rfl

theorem positive_infinity : Depth.inner .infinite = some .infinite := rfl

theorem clamped_negative (n : Nat) :
    Depth.ofOffset (.negative n) = .finite 0 ∧ Depth.ofOffset .negInfinity = .finite 0 :=
  ⟨rfl,rfl⟩

end JsProof.Objects.ArrayFlat
