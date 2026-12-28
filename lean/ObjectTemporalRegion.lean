import ObjectTemporalZoneClock

/-!
A finite projection of the ECMA-402 named time zones. Match in ASCII
case-insensitive order and return the Identifier, including the spelling
of a Link. No rejection is inferred when the table does not cover a key.
Extra host entries that agree on this projection are immaterial.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Region
open Values (Text)

def names : List String :=
  ["America/Vancouver","America/Los_Angeles","America/New_York","Asia/Kolkata",
   "Asia/Calcutta","Europe/Vienna","Pacific/Apia","Africa/Monrovia","Australia/Sydney",
   "America/Toronto","Europe/Berlin","Asia/Tokyo","Europe/London","America/Sao_Paulo"]

def entries := names.map fun name => name.toByteArray.data.toList.map UInt8.toNat

def matching (x y : Text) := decide (x.map ISO.lowerASCII = y.map ISO.lowerASCII)

def search (xs : List Text) (x : Text) := xs.find? (matching x)

def key (s : Text) : Option Text := do
  if (ZoneString.early s).isSome then none
  else
    match ZoneString.parts s with
    | some (_,annotation) => annotation
    | none => some s

def parse (s : Text) := (key s).bind (search entries)

structure Host where
  lookup : Text → Option Text
  covers : ∀ x y, search entries x = some y → lookup x = some y

def covered : Host := ⟨search entries,fun _ _ h => h⟩

theorem found {xs : List Text} {x y : Text} (ok : search xs x = some y) :
    y ∈ xs ∧ x.map ISO.lowerASCII = y.map ISO.lowerASCII := by
  induction xs with
  | nil => cases ok
  | cons a l ih =>
    rw [search,List.find?_cons] at ok
    split at ok
    · rename_i eq
      cases ok
      exact ⟨.head _,of_decide_eq_true eq⟩
    · obtain ⟨mem,name⟩ := ih ok
      exact ⟨.tail _ mem,name⟩

theorem resolved {s y} (h : Host) (ok : parse s = some y) :
    ∃ x, key s = some x ∧ h.lookup x = some y ∧
      y ∈ entries ∧ x.map ISO.lowerASCII = y.map ISO.lowerASCII := by
  cases hit : key s with
  | none => rw [parse,hit] at ok;cases ok
  | some x =>
    rw [parse,hit] at ok
    exact ⟨x,rfl,h.covers _ _ ok,found ok⟩

end JsProof.Objects.Temporal.Region
