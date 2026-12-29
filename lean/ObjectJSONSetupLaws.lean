import ObjectJSONSetupMachine

/-! The property list preserves first occurrence. Only array
replacers can produce a list, duplicate names never cause a second
serialization read, and spacing is at most ten UTF-16 code units. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONSetup
open Reviver (Through)
open Values (Text)
open JSONWrite (Filter)

variable {S : Type} {ops : Ops S} {s : Heap S}

theorem gap_bound (v : Value) : (gap v).length ≤ 10 := by
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      rw [gap,List.length_replicate]
      exact Nat.min_le_left _ _
    | text xs =>
      rw [gap,List.length_take]
      exact Nat.min_le_left _ _
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem has_iff (xs : List Text) (x : Text) : has xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun no => by cases no),(fun no => by cases no)⟩
  | cons y ys ih =>
    change (decide (y = x) || has ys x) = true ↔ _
    rw [List.mem_cons]
    by_cases eq : y = x
    · rw [decide_eq_true eq]
      exact ⟨fun _ => .inl eq.symm,fun _ => rfl⟩
    · rw [decide_eq_false eq]
      exact ⟨fun yes => .inr (ih.mp yes),fun yes => ih.mpr (yes.resolve_left (Ne.symm eq))⟩

theorem repeated {xs : List Text} {x} (seen : x ∈ xs) : remember xs (some x) = xs := by
  rw [remember,ite_eq_left ((has_iff _ _).mpr seen)]

theorem first {xs : List Text} {x} (newKey : x ∉ xs) :
    remember xs (some x) = xs ++ [x] := by
  rw [remember,ite_eq_right (fun h => newKey ((has_iff _ _).mp h))]

theorem append_fresh {xs : List Text} {x} (distinct : xs.Nodup) (fresh : x ∉ xs) :
    (xs ++ [x]).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨(fun no => by cases no),.nil⟩
  | cons y ys ih =>
    obtain ⟨missing,tail⟩ := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail (fun found => fresh (.tail y found))⟩
    intro found
    rcases List.mem_append.mp found with earlier|last
    · exact missing earlier
    · have eq := List.mem_singleton.mp last
      subst y
      exact fresh (.head _)

theorem unique_step {xs : List Text} (old : xs.Nodup) (x : Option Text) :
    (remember xs x).Nodup := by
  cases x with
  | none => exact old
  | some key =>
    by_cases h : has xs key = true
    · rw [repeated ((has_iff _ _).mp h)]
      exact old
    · have fresh : key ∉ xs := fun yes => h ((has_iff _ _).mpr yes)
      rw [first fresh]
      exact append_fresh old fresh

theorem distinct_keys {i ix keys t} {initial : List Text} (old : initial.Nodup)
    (ok : ReadKeys ops i ix initial s (.normal (.list keys),t)) : keys.Nodup := by
  induction ix generalizing initial s with
  | nil =>
    rw [ReadKeys] at ok
    cases ok
    exact old
  | cons j js ih =>
    rw [ReadKeys] at ok
    cases ok with
    | normal _ second =>
      cases second with
      | normal _ steps => exact ih (unique_step old _) steps

theorem setup_abrupt {n proto v replacer space error t}
    (bad : Choose ops s replacer (.throwValue error,t)) :
    Run ops n proto s v replacer space (.throwValue error,t) := Through.throw (Through.throw bad)

theorem width_abrupt {n proto v replacer space filter t error u}
    (ok : Choose ops s replacer (.normal filter,t))
    (bad : Width ops t space (.throwValue error,u)) :
    Run ops n proto s v replacer space (.throwValue error,u) :=
  Through.throw (Through.normal ok (Through.throw bad))

theorem width_bound {v text t} (ok : Width ops s v (.normal text,t)) : text.length ≤ 10 := by
  cases v with
  | primitive | symbol => cases ok; exact gap_bound _
  | object i =>
    rw [Width] at ok
    cases ok with
    | normal _ result => cases result; exact gap_bound _

theorem configured_width {v space cfg t} (ok : Plan ops s v space (.normal cfg,t)) :
    cfg.gap.length ≤ 10 := by
  cases ok with
  | normal _ step =>
    cases step with
    | normal got result => cases result; exact width_bound got

theorem listed {v keys t} (ok : Choose ops s v (.normal (.list keys),t)) : keys.Nodup := by
  cases v with
  | primitive | symbol => cases ok
  | object i =>
    rw [Choose] at ok
    cases yes : ops.writer.callable i with
    | true => rw [yes] at ok; cases ok
    | false =>
      rw [yes] at ok
      cases ok with
      | @normal arr _ _ _ rest =>
        cases arr with
        | false => cases rest
        | true =>
          rw [Properties] at rest
          cases rest with
          | normal _ found => exact distinct_keys .nil found

theorem configured_keys {v space cfg t keys} (ok : Plan ops s v space (.normal cfg,t))
    (selected : cfg.filter = .list keys) : keys.Nodup := by
  cases ok with
  | normal chose step =>
    cases step with
    | normal _ result =>
      cases result
      dsimp only at selected
      subst_vars
      exact listed chose

end JsProof.Objects.JSONSetup
