import ObjectIntlZoneCaseSet

/-!
Stable union leaves any already accumulated prefix untouched. The
membership proof covers identifiers introduced by either source.
The prefix bound is used only for the diagnostic execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneCase
open Values (Text)
open Locales (text)
open Options (ascii)
open Catalogue (Zone Zones)
open NamedZone (Edition select fold uppercase)

open Canonical (add admitted)

theorem members (x seen xs) : x ∈ store seen xs ↔ x ∈ seen ∨ x ∈ xs := by
  induction xs generalizing seen with
  | nil => exact ⟨.inl,fun e => by rcases e with yes|no; exact yes;cases no⟩
  | cons y ys ih =>
    rw [store,ih,add]
    split
    · next hit =>
      have yes := Canonical.admits hit
      constructor
      · rintro (a|b)
        · exact .inl a
        · exact .inr (.tail _ b)
      · rintro (a|b)
        · exact .inl a
        · cases b with
          | head => exact .inl yes
          | tail _ ok => exact .inr ok
    · rw [List.mem_append,List.mem_singleton,List.mem_cons,or_assoc]

theorem distinct {seen xs} (ok : seen.Nodup) : (store seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => exact ok
  | cons x xs ih =>
    apply ih
    rw [add]
    split
    · exact ok
    · next no => exact Canonical.extend ok (fun mem => no (Canonical.admits_iff.mpr mem))

theorem chain (seen : List Text) (x : Text) (ys) :
    (seen ++ [x]) ++ ys = seen ++ x::ys := by
  induction seen with
  | nil => rfl
  | cons y xs ih => exact congrArg (List.cons y) ih

theorem noMore (xs : List Text) : xs = xs ++ [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons y) ih

theorem longer (seen xs) : ∃ tail, store seen xs = seen ++ tail := by
  induction xs generalizing seen with
  | nil => exact ⟨[],noMore _⟩
  | cons x xs ih =>
    obtain ⟨t,eq⟩ := ih (add seen x)
    have update : ∃ ys, add seen x ++ t = seen ++ ys := by
      by_cases ok : admitted x seen = true
      · have hit : add seen x = seen := ite_eq_left ok
        exact ⟨t,congrArg (fun u => u ++ t) hit⟩
      · have hit : add seen x = seen ++ [x] := ite_eq_right ok
        exact ⟨x::t,(congrArg (fun u => u ++ t) hit).trans (chain seen x t)⟩
    obtain ⟨ys,result⟩ := update
    exact ⟨ys,eq.trans result⟩

theorem combine (seen xs ys) : store seen (xs ++ ys) = store (store seen xs) ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => exact ih (add seen x)

theorem stable {xs} (ok : store [] xs = xs) (tail) :
    ∃ rest, store [] (xs ++ tail) = xs ++ rest := by
  rw [combine,ok]
  exact longer xs tail

end JsProof.Objects.Intl.ZoneCase
