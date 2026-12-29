import ObjectIteratorZipScan

/-!
Every yielded row retains the original width and column order. Only a
longest zip can substitute padding. Once a lane has finished it never
reactivates. Exhausting every iterator cannot yield an all-padding row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

private theorem prior_normal {A : Type} {v : A} {result : Outcome S (Option Value)}
    {prior : Completion A}
    (ok : (Assignment.Closing.finish prior result).1 = .normal v) : prior = .normal v := by
  cases prior with
  | typeError | throwValue => cases ok
  | normal w =>
    obtain ⟨c,t⟩ := result
    cases c with
    | typeError | throwValue => cases ok
    | normal value =>
      cases value with
      | none => exact ok
      | some x => cases x <;> first | exact ok | cases ok

theorem Unwound.prior {A : Type} {ops : Hooks S} {rs h p} {out : Outcome S A} {x : A}
    (u : Unwound ops h p rs out) (ok : out.1 = .normal x) : p = .normal x := by
  induction u with
  | nil => exact ok
  | cons _ one ih =>
    obtain ⟨_,_,rfl⟩ := one
    exact ih (prior_normal ok)

inductive Columns : Mode → List Lane → List Lane → List Value → Prop where
  | nil : Columns mode [] [] []
  | item (tail : Columns mode xs ys vs) :
      Columns mode (⟨some r,p⟩::xs) (⟨some r,p⟩::ys) (v::vs)
  | pad (tail : Columns .longest xs ys vs) :
      Columns .longest (⟨opt,p⟩::xs) (⟨none,p⟩::ys) (p::vs)

theorem Columns.width {mode xs ys vs} (c : Columns mode xs ys vs) :
    ys.length = xs.length ∧ vs.length = xs.length := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | item _ ih | pad _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem Columns.stable {mode xs ys vs} (c : Columns mode xs ys vs)
    (fixed : mode ≠ .longest) : ys = xs := by
  induction c with
  | nil => rfl
  | item _ ih => rw [ih fixed]
  | pad => exact False.elim (fixed rfl)

theorem Columns.sublist {mode xs ys vs} (c : Columns mode xs ys vs) :
    (live ys).Sublist (live xs) := by
  induction c with
  | nil => exact .slnil
  | item _ ih => exact .cons_cons _ ih
  | @pad _ _ _ opt _ _ ih =>
    cases opt with
    | some _ => exact .cons _ ih
    | none => exact ih

private theorem live_append (a b : List Lane) : live (a ++ b) = live a ++ live b := by
  induction a with
  | nil => rfl
  | cons lane rest ih =>
    obtain ⟨opt,pad⟩ := lane
    cases opt with
    | none => exact ih
    | some r => exact congrArg (List.cons r) ih

private theorem live_reverse (rs : List Lane) :
    live rs.reverse = (live rs).reverse := by
  induction rs with
  | nil => rfl
  | cons lane rs ih =>
    rw [List.reverse_cons,live_append,ih]
    obtain ⟨opt,pad⟩ := lane
    cases opt with
    | none => exact List.append_nil _
    | some r => exact (List.reverse_cons (a := r) (as := live rs)).symm

def Shape (mode : Mode) (before : Row) (rs : List Lane) (row : Row) : Prop :=
  live row.lanes ≠ [] ∧ ∃ lanes values, Columns mode rs lanes values ∧
    row.lanes = before.lanes.reverse ++ lanes ∧ row.values = before.values.reverse ++ values

private theorem Shape.cons {mode before rs row lane carry v}
    (rest : Shape mode (Row.add before carry v) rs row)
    (step : ∀ ys vs, Columns mode rs ys vs → Columns mode (lane::rs) (carry::ys) (v::vs)) :
    Shape mode before (lane::rs) row := by
  obtain ⟨alive,ys,vs,valid,h,k⟩ := rest
  refine ⟨alive,_,_,step ys vs valid,?_,?_⟩
  · rw [h,Row.add,List.reverse_cons,List.append_assoc]
    rfl
  · rw [k,Row.add,List.reverse_cons,List.append_assoc]
    rfl

theorem Scanned.shape {ops : Hooks S} {mode rs before h out row}
    (run : Scanned ops mode rs before h out) (ok : out.1 = .normal (some row)) :
    Shape mode before rs row := by
  induction run with
  | @endOfRow _ b _ =>
    unfold emit at ok
    split at ok
    · cases ok
    · next nonempty =>
      cases ok
      refine ⟨?_,[],[],.nil,(List.append_nil _).symm,(List.append_nil _).symm⟩
      change live b.lanes.reverse ≠ []
      rw [live_reverse]
      intro empty
      have orig : live b.lanes = [] := by
        rw [← List.reverse_reverse (live b.lanes),empty]
        rfl
      rw [orig] at nonempty
      exact nonempty rfl
  | padding _ ih | longest _ _ _ ih =>
    exact (ih ok).cons (fun _ _ tail => .pad tail)
  | item _ _ ih => exact (ih ok).cons (fun _ _ tail => .item tail)
  | shortest _ d | strictTail _ _ d => cases d.prior ok
  | failed _ d =>
    have impossible := d.prior ok
    exact False.elim ((fun {x : Reason} (bad : abrupt x = (.normal (some row) : Completion _)) =>
      by cases x <;> cases bad) impossible)
  | strictHead _ _ p => cases (p.complete ok).1
  | last => cases ok

theorem yielded {ops : Hooks S} {mode rs h t row}
    (run : scan ops mode rs {} h = some (.normal (some row),t)) :
    live row.lanes ≠ [] ∧ Columns mode rs row.lanes row.values := by
  obtain ⟨alive,_,_,cols,lanes,values⟩ := (scan_iff.mp run).shape rfl
  refine ⟨alive,?_⟩
  rw [lanes,values]
  exact cols

end JsProof.Objects.Iteration.Zip
