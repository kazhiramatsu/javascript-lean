import ObjectLiteralReplaceSubstitution
import ObjectRegExpCaptureArray

/-! Recover the capture-free Material from the actual match-array
descriptors, including the own undefined groups slot. No inherited
property, prototype shape or effectful conversion hook is assumed. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)
open RegExpReplace (NumberRead Extracted Material)
open Outcome (Follows)

variable {S : Type} {ops : RegExpExec.Ops S} {h : Heap S} {id : ObjectId}
  {k : Key} {o : Object} {w e c : Bool} {v : Value} {n i : Nat} {s q : Text}

theorem own_read (fuel : 0 < ops.fuel) (node : h.node id = some o)
    (property : o.own k = some (.data v w e c)) :
    RegExpExec.Read ops h id k (.normal v,h) := by
  apply RegExpExec.read_iff.mp
  unfold RegExpExec.get Objects.get
  cases left : ops.fuel with
  | zero => rw [left] at fuel;cases fuel
  | succ n =>
    rw [search,node]
    dsimp only
    rw [property]
    rfl

theorem number_read (fuel : 0 < ops.fuel) (node : h.node id = some o)
    (property : o.own k = some (.data (.primitive (.number (.ofNat n))) w e c)) :
    NumberRead ops h id k (.normal (.ofNat n),h) :=
  Follows.normal (own_read fuel node property) (Strings.coerce_iff.mp rfl)

theorem captured (ok : At s q i) :
    (entry s q i).start.substring (entry s q i).stop = q := by
  change (s.drop i).take (i+q.length-i) = q
  rw [Nat.add_sub_cancel_left,ok.2]

theorem capture_read {api : Strings.Ops S} (ok : At s q i) (valid : Text.Representable q) :
    Strings.Coerced api h (entry s q i).full .string api.codec.asText (.normal q,h) := by
  rw [RegExpCore.Hit.full,captured ok]
  apply Strings.coerce_iff.mp
  change ((if Strings.allowed q then some (Completion.normal q) else none).map
    fun x => (x,h)) = some (.normal q,h)
  rw [ite_eq_left (Strings.allowed_iff.mpr valid)]
  rfl

theorem extract {budget : Nat} (fuel : 0 < ops.fuel) (bound : s.length ≤ ArraySearch.limit)
    (valid : Text.Representable q) (atPos : At s q i) (node : h.node id = some o)
    (fields : RegExpCore.Entries o s 0 (entry s q i)) :
    Extracted ops budget s.length id h (.normal (record q i),h) := by
  apply Follows.normal (number_read (n := 1) fuel node fields.length)
  apply Follows.normal (own_read fuel node fields.full)
  apply Follows.normal (capture_read atPos valid)
  apply Follows.normal (number_read (n := i) fuel node fields.index)
  rw [RegExpReplace.exact_position (Occurrence.bounded atPos) bound,
    ArraySearch.length_nat (show 1 ≤ ArraySearch.limit by decide)]
  exact ⟨Nat.zero_le _,Follows.normal (RegExpReplace.gatherCaptures_iff.mp rfl)
    (Follows.normal (own_read fuel node fields.groups) rfl)⟩

theorem extract_array {proto budget : Nat} (fuel : 0 < ops.fuel)
    (bound : s.length ≤ ArraySearch.limit) (valid : Text.Representable q)
    (atPos : At s q i)
    (node : h.node id = some (RegExpCore.array proto s 0 (entry s q i))) :
    RegExpReplace.extract ops budget s.length id h = some (.normal (record q i),h) :=
  RegExpReplace.extract_iff.mpr
    (extract fuel bound valid atPos node (RegExpCore.entries (by decide) ..))

end JsProof.Objects.LiteralReplace
