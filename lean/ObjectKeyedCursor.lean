import ObjectKeyedMethods

/-!
Live key scans for ECMA-262 (2025) §§24.1.5.1 and 24.2.6.1.
The cursor holds the next physical slot, including tombstones. Every
resume sees the current table. Completion is permanent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

inductive Cursor where
  | openAt (index : Nat)
  | closed
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Scan where
  | done
  | yield (entry : Entry) (next : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Scan.cursor : Scan → Cursor
  | .done => .closed
  | .yield _ n => .openAt n

def seek : Table → Option (Entry × Nat)
  | [] => none
  | none::xs => (seek xs).map fun (e,n) => (e,n+1)
  | some e::_ => some (e,0)

inductive First : Table → Entry → Nat → Prop
  | head : First (some e::xs) e 0
  | skip : First xs e n → First (none::xs) e (n+1)

def advance (xs : Table) : Cursor → Scan
  | .closed => .done
  | .openAt i =>
    match seek (xs.drop i) with
    | none => .done
    | some (e,n) => .yield e (i+(n+1))

inductive Advanced (xs : Table) : Cursor → Scan → Prop
  | closed : Advanced xs .closed .done
  | endOf : elements (xs.drop i) = [] → Advanced xs (.openAt i) .done
  | live : First (xs.drop i) e n → Advanced xs (.openAt i) (.yield e (i+(n+1)))

variable {xs ys : Table} {e : Entry} {i n j : Nat} {c : Cursor} {out : Scan}

theorem seek_iff : seek xs = some (e,n) ↔ First xs e n := by
  constructor
  · intro ok
    induction xs generalizing n with
    | nil => cases ok
    | cons slot xs ih =>
      cases slot with
      | some _ => cases ok;exact .head
      | none =>
        rw [seek] at ok
        cases hit : seek xs with
        | none => rw [hit] at ok;cases ok
        | some p =>
          cases p
          rw [hit] at ok
          cases ok
          exact .skip (ih hit)
  · intro ok
    induction ok with
    | head => rfl
    | skip _ ih => rw [seek,ih];rfl

theorem seek_none : seek xs = none ↔ elements xs = [] := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons slot xs ih =>
    cases slot with
    | some _ => constructor <;> intro eq <;> cases eq
    | none =>
      rw [seek,elements,← ih]
      cases seek xs <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem First.split (ok : First xs e n) :
    n < xs.length ∧ elements xs = e::elements (xs.drop (n+1)) := by
  induction ok with
  | head => exact ⟨Nat.zero_lt_succ _,rfl⟩
  | skip _ ih => exact ⟨Nat.succ_lt_succ ih.1,ih.2⟩

theorem advance_iff : advance xs c = out ↔ Advanced xs c out := by
  constructor
  · intro ok
    cases ok
    cases c with
    | closed => exact .closed
    | openAt i =>
      rw [advance]
      cases got : seek (xs.drop i) with
      | none => exact .endOf (seek_none.mp got)
      | some p => cases p;exact .live (seek_iff.mp got)
  · intro ok
    cases ok with
    | closed => rfl
    | endOf empty => rw [advance,seek_none.mpr empty]
    | live hit => rw [advance,seek_iff.mpr hit]

theorem Advanced.progress (ok : Advanced xs (.openAt i) (.yield e j)) :
    i < j ∧ j ≤ xs.length ∧ elements (xs.drop i) = e::elements (xs.drop j) := by
  cases ok with
  | @live _ _ n hit =>
    obtain ⟨bound,tail⟩ := hit.split
    rw [List.length_drop] at bound
    rw [List.drop_drop] at tail
    exact ⟨Nat.lt_add_of_pos_right (Nat.zero_lt_succ _),
      Nat.le_trans (Nat.add_le_add_left bound i)
        (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt bound))))),tail⟩

theorem exhausted_stays (ok : Advanced xs c .done) (ys : Table) :
    Advanced ys (advance xs c).cursor .done := by
  rw [advance_iff.mpr ok]
  exact .closed

theorem next_after_append (xs : Table) (e : Entry) :
    Advanced (xs ++ [some e]) (.openAt xs.length) (.yield e (xs.length+1)) := by
  apply Advanced.live (n := 0)
  rw [List.drop_left]
  exact .head

end JsProof.Objects.Keyed
