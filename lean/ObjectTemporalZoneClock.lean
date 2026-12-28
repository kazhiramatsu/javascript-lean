import ObjectTemporalZoneParse

/-!
Separate host data from the ISO projection. The stored coordinate of
a zoned result is always UTC. Its identifier is a separate field. The
three plain results receive valid civil fields with an exact round
trip for the selected offset. No assumption about elapsed time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.ZoneString
open Values

open ISO.Bounds (Stamp zoneNS)

structure Civil (v : Zone) extends Now.Reading where
  date : Date
  time : Time
  validDate : date.date = true
  validTime : time.valid = true
  validPair : date.dateTime time = true
  roundTrip : date.utc time = ns + zoneNS v

def Sample (v : Zone) : Now.Kind → Type
  | .zonedDateTime | .instant => Now.Reading
  | _ => Civil v

def stamp {v : Zone} : (k : Now.Kind) → Sample v k → Stamp
  | .instant,x => ⟨.instant x.ns,none,none⟩
  | .zonedDateTime,x => ⟨.zonedUTC x.ns,v,none⟩
  | .plainDate,x => ⟨.date x.date,none,none⟩
  | .plainTime,x => ⟨.time x.time,none,none⟩
  | .plainDateTime,x => ⟨.dateTime x.date x.time,none,none⟩

variable {v : Zone}

theorem facts (k : Now.Kind) (x : Sample v k) :
    (stamp k x).payload.family = k.family ∧ (stamp k x).payload.valid = true := by
  cases k with
  | instant | zonedDateTime => exact ⟨rfl,x.legal⟩
  | plainDate => exact ⟨rfl,x.validDate⟩
  | plainTime => exact ⟨rfl,x.validTime⟩
  | plainDateTime => exact ⟨rfl,x.validPair⟩

theorem in_range (ok : bounded v) : validInstant (-(zoneNS v)) = true := by
  apply (instant_iff _).mpr
  change (v.getD 0).natAbs < 1440 at ok
  have cap : (zoneNS v).natAbs ≤ 86400000000000 := by
    rw [zoneNS,Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul_right 1000000000 (Nat.mul_le_mul_right 60 (Nat.le_of_lt ok))
  have upper (a : Int) (b : a.natAbs ≤ 86400000000000) : a ≤ limit :=
    Int.le_trans Int.le_natAbs
      (Int.ofNat_le.mpr (Nat.le_trans b (by decide : 86400000000000 ≤ 8640000000000000000000)))
  exact ⟨Int.neg_le_neg (upper _ cap),upper _ (by rw [Int.natAbs_neg]; exact cap)⟩

def midnight (ok : bounded v) : Civil v where
  ns := -(zoneNS v)
  legal := in_range ok
  date := ⟨1970,1,1⟩
  time := {}
  validDate := by decide
  validTime := by decide
  validPair := by decide
  roundTrip := by simp only [Temporal.epoch,Int.add_left_neg]

def witness (ok : bounded v) (k : Now.Kind) : Sample v k := by
  cases k with
  | instant | zonedDateTime => exact Now.epoch.toReading
  | _ => exact midnight ok

def Clock := ∀ (k : Now.Kind) (v : Zone), bounded v → Nat → Sample v k

def exampleClock : Clock := fun k _ ok _ => witness ok k

theorem clockExists : Nonempty Clock := ⟨exampleClock⟩

end JsProof.Objects.Temporal.ZoneString
