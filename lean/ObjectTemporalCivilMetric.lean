import ObjectTemporalCivilYear

/-!
Calendar getters read an ISO payload. A civil year used at construction
is forgotten on the way to the getter. The inverse checks an estimate
and its two neighbours against complete provider intervals. No bound
on the error of the estimate is assumed. A miss produces no proof.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.Temporal.Civil
namespace Metric

inductive Lunar where
  | chinese | dangi | hebrew | umm
  deriving Repr, Lean.ToExpr, DecidableEq

def Lunar.system : Lunar → System
  | .chinese => .chinese
  | .dangi => .dangi
  | .hebrew => .hebrew
  | .umm => .umalqura

def ofName : String → Option Lunar
  | "chinese" => some .chinese
  | "dangi" => some .dangi
  | "hebrew" => some .hebrew
  | "islamic-umalqura" => some .umm
  | _ => none

theorem roundtrip (c : Lunar) : ofName c.system.name = some c := by cases c <;> rfl

def estimate (c : Lunar) (d : Int) : Int :=
  match c with
  | .umm => 1389 + d * 100 / 35437
  | .hebrew => 5730 + d * 100 / 36524
  | _ => 1970 + d * 100 / 36524

def interior (r : Year) (d : Int) :=
  r.start ≤ d ∧ d < r.start + (r.widths.sum : Int)

def candidate (c : Lunar) (d y : Int) : Option (Int × Year) :=
  match c.system.plan y with
  | none => none
  | some r =>
    if r.start ≤ d ∧ d < r.start + (r.widths.sum : Int) then some (y,r) else none

def locate (c : Lunar) (d : Int) : Option (Int × Year) :=
  let n := estimate c d
  candidate c d n <|> candidate c d (n-1) <|> candidate c d (n+1)

private theorem hit {c d y n r} (h : candidate c d n = some (y,r)) :
    c.system.plan y = some r ∧ interior r d := by
  unfold candidate at h
  split at h
  · contradiction
  · next z found =>
    split at h
    · next good => cases h; exact ⟨found,good⟩
    · contradiction

theorem located {c d y r} (h : locate c d = some (y,r)) :
    c.system.plan y = some r ∧ interior r d := by
  let n := estimate c d
  cases a : candidate c d n with
  | some x =>
    have eq : locate c d = some x := by
      change (candidate c d n <|> candidate c d (n-1) <|> candidate c d (n+1)) = _
      rw [a]
      rfl
    rw [eq] at h
    cases h
    exact hit a
  | none =>
    cases b : candidate c d (n-1) with
    | some x =>
      have eq : locate c d = some x := by
        change (candidate c d n <|> candidate c d (n-1) <|> candidate c d (n+1)) = _
        rw [a,b]
        rfl
      rw [eq] at h
      cases h
      exact hit b
    | none =>
      change (candidate c d n <|> candidate c d (n-1) <|> candidate c d (n+1)) = _ at h
      rw [a,b] at h
      exact hit (n:=n+1) h

def contiguous (c : Lunar) (y : Int) (r : Year) : Bool :=
  match c.system.plan (y+1) with
  | none => false
  | some after => decide (after.start = r.start + (r.widths.sum : Int))

structure Covers (c : Lunar) (y d : Int) (r : Year) : Prop where
  found : locate c d = some (y,r)
  provided : c.system.plan y = some r
  between : interior r d
  following : ∃ after, c.system.plan (y+1) = some after ∧
    after.start - r.start = (r.widths.sum : Int)

def checked (c : Lunar) (y d : Int) (r : Year) : Bool :=
  decide (locate c d = some (y,r)) && contiguous c y r

theorem covers {c y d r} (h : checked c y d r = true) : Covers c y d r := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨found,next⟩ := h
  obtain ⟨plan,inside⟩ := located found
  refine ⟨found,plan,inside,?_⟩
  unfold contiguous at next
  split at next
  · contradiction
  · next after ok =>
    refine ⟨after,ok,?_⟩
    rw [decide_eq_true_eq] at next
    rw [next,Int.add_comm,Int.add_sub_cancel]

end Metric
end JsProof.Objects.Temporal.Civil
