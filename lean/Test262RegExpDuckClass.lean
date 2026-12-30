import Test262RegExpDuckScan

/-! The two scripts differ in the override of the flags accessor.
All other members must be present with the exact role captured by
the operational model, including order of the two cursor writes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDuck

def declaration (flags : Bool) : List Header :=
  [.start,.constructor,.create,.wrapped,.allocate,.ending,.cursor,.writable,.close,.made,.close,
   .exec,.save,.attempt,.forward,.cleanup,.either,.store,.close,.close,.getter "source"] ++
  (if flags then [.getter "flags"] else []) ++
  [.getter "global",.getter "ignoreCase",.getter "multiline",.getter "sticky",
   .getter "unicode",.close]

variable {α : Type}

def consume (view : α → Option Header) : List Header → List α → Option (List α)
  | [],xs => some xs
  | _ :: _,[] => none
  | h :: hs,x :: xs => if view x = some h then consume view hs xs else none

inductive Headed (view : α → Option Header) : List Header → List α → List α → Prop where
  | done : Headed view [] xs xs
  | next : view x = some h → Headed view hs xs ys → Headed view (h :: hs) (x :: xs) ys

theorem headed (ok : consume view hs xs = some ys) : Headed view hs xs ys := by
  induction hs generalizing xs with
  | nil => cases ok; exact .done
  | cons h hs ih =>
    cases xs with
    | nil => cases ok
    | cons x xs =>
      rw [consume] at ok
      split at ok
      next yes => exact .next yes (ih ok)
      next => cases ok

end JsProof.Test262.RegExpDuck
