import ObjectTemporalBalanceLaws

/-!
Default differences in the ISO calendar. A nonzero difference
between year-months first needs two representable reference dates.
Equal values take the zero branch before projecting to those dates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO.Bounds
open Values

inductive Answer where
  | instanceValue
  | comparison (sign : Int)
  | same (answer : Bool)
  | difference (value : Duration)
  deriving Repr, Lean.ToExpr

inductive Verdict where
  | normal (value : Answer)
  | range (reason : Reason)
  deriving Repr, Lean.ToExpr

def Verdict.success : Verdict → Bool
  | .normal _ => true
  | .range _ => false

def Verdict.valid : Verdict → Bool
  | .normal (.difference d) => d.valid
  | .normal (.comparison n) => decide (n = -1 ∨ n = 0 ∨ n = 1)
  | _ => true

def signum (n : Int) : Int := if n < 0 then -1 else if n = 0 then 0 else 1

def compare (a b : Payload) : Option Verdict := do
  guard (a.family = b.family)
  let delta := (← metric a) - (← metric b)
  return .normal (.comparison (signum delta))

def same (arg : Stamp) (base : Payload) : Option Verdict :=
  if arg.payload.family = base.family then
    some (.normal (.same (decide (arg.payload = base) && arg.zone.isNone)))
  else none

def difference (start stop : Payload) : Option Verdict :=
  if start.family = stop.family then
    if start ≠ stop ∧ (!refOK start || !refOK stop) = true then some (.range .reference)
    else
      match metric start,metric stop with
      | some a,some b =>
        match verified (.ofFamily start.family) (b-a) with
        | some d => some (.normal (.difference d))
        | none => none
      | _,_ => none
  else none

theorem difference_valid {a b d} (hit : difference a b = some (.normal (.difference d))) :
    a.family = b.family ∧
    (a ≠ b → refOK a = true ∧ refOK b = true) ∧
    ∃ x y, metric a = some x ∧ metric b = some y ∧
      Balanced (.ofFamily a.family) (y-x) d := by
  unfold difference at hit
  split at hit <;> try cases hit
  next family =>
    split at hit <;> try cases hit
    next ok =>
      split at hit <;> try cases hit
      next x y left right =>
        split at hit <;> try cases hit
        next amount done =>
          refine ⟨family,?_,_,_,left,right,balanced_iff.mp done⟩
          intro ne
          cases u : refOK a <;> cases v : refOK b
          · exact False.elim (ok ⟨ne,by rw [u];rfl⟩)
          · exact False.elim (ok ⟨ne,by rw [u];rfl⟩)
          · exact False.elim (ok ⟨ne,by rw [u,v];rfl⟩)
          · exact ⟨rfl,rfl⟩

theorem difference_range {a b e} (hit : difference a b = some (.range e)) :
    a.family = b.family ∧ a ≠ b ∧ (refOK a = false ∨ refOK b = false) ∧ e = .reference := by
  unfold difference at hit
  split at hit <;> try cases hit
  next family =>
    split at hit
    · next bad =>
      cases hit
      exact ⟨family,bad.1,by simpa only [Bool.or_eq_true,Bool.not_eq_true'] using bad.2,rfl⟩
    · split at hit <;> try cases hit
      split at hit <;> cases hit

theorem minimum_month :
    let low := Payload.yearMonth ⟨-271821,4,1⟩
    let epoch := Payload.yearMonth ⟨1970,1,1⟩
    difference low epoch = some (.range .reference) ∧
    difference epoch low = some (.range .reference) ∧
    difference low low = some (.normal (.difference {})) := ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.ISO.Bounds
