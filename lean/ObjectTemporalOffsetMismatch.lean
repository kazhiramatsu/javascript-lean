import ObjectTemporalZoneParse
import ObjectTemporalRoundLaws

/-!
InterpretISODateTimeOffset with a numeric offset and reject policy.
The accepted subset has a single UTC or fixed-minute candidate. Distinguish
an invalid bracketed zone from a genuine disagreement after parsing both
fields. Unknown zones and unsupported inputs supply no certificate.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.OffsetMismatch
open Values (Number Text)

abbrev Zone := ZoneString.Zone

def minuteNs : Int := 60 * nsPerSecond

def possible (wall : Int) (key : Zone) (candidate : Int) :=
  candidate + ISO.Bounds.zoneNS key = wall

def accepts (wall candidate supplied : Int) (minutes : Bool) :=
  let actual := wall - candidate
  actual = supplied ∨ (minutes = true ∧ Rounding.rounded .nearUp actual minuteNs = supplied)

/-- UTC and fixed offset zones supply exactly one candidate in range. -/
theorem unique (wall : Int) (key : Zone) (candidate : Int) :
    possible wall key candidate ↔ candidate = wall - ISO.Bounds.zoneNS key :=
  by
    constructor
    · intro h
      unfold possible at h
      rw [← h,Int.add_sub_cancel]
    · intro h
      unfold possible
      rw [h,Int.sub_add_cancel]

/-- The candidate is rounded, never the offset in the input. Every fixed
    offset is a whole number of minutes, including negative values. -/
theorem rounded (key : Zone) :
    Rounding.rounded .nearUp (ISO.Bounds.zoneNS key) minuteNs = ISO.Bounds.zoneNS key := by
  unfold ISO.Bounds.zoneNS
  rw [Int.mul_assoc]
  exact Rounding.exact_multiple _ _ (by decide)

theorem accepts_iff {wall candidate : Int} {key : Zone} (h : possible wall key candidate)
    (minutes : Bool) (supplied : Int) :
    accepts wall candidate supplied minutes ↔ ISO.Bounds.zoneNS key = supplied := by
  have diff : wall - candidate = ISO.Bounds.zoneNS key := by
    rw [(unique _ _ _).mp h,Int.sub_sub_self]
  unfold accepts
  dsimp only
  rw [diff,rounded]
  exact ⟨fun h => h.elim id And.right,Or.inl⟩

structure Fields where
  day : Date
  clock : Time
  offset : Text
  zone : Text
  deriving Lean.ToExpr

def Fields.wall (f : Fields) := f.day.utc f.clock

def Fields.ready (f : Fields) :=
  f.day.valid && f.clock.valid && ISO.Bounds.inDays f.day

def read (s : Text) : Option Fields := do
  let (d,84::t) ← ISO.date s | none
  let (clock,rest) ← ISO.clock true t
  let (offset,some name) ← ZoneString.split rest | none
  return ⟨d,clock,offset,name⟩

inductive Outcome where
  | invalidAnnotation
  | mismatch
  | instant (ns : Int)
  deriving DecidableEq, Lean.ToExpr

def fixed (f : Fields) (supplied : Int) (key : Zone) : Option Outcome :=
  let utc := f.wall - ISO.Bounds.zoneNS key
  if validInstant utc then
    if ISO.Bounds.zoneNS key = supplied then some (.instant utc) else some .mismatch
  else none

def interpret (f : Fields) : Option Outcome :=
  if !f.ready then none else
  match ISO.numericOffset f.offset, ZoneString.identifier f.zone with
  | some _, some (.invalid .subminute) => some .invalidAnnotation
  | some ns, some (.valid key) => fixed f ns key
  | _,_ => none

inductive Rejected (f : Fields) : Prop
  | bad {supplied} (offset : ISO.numericOffset f.offset = some supplied)
      (annotation : ZoneString.identifier f.zone = some (.invalid .subminute))
  | clash {supplied key candidate}
      (ready : f.ready = true)
      (offset : ISO.numericOffset f.offset = some supplied)
      (annotation : ZoneString.identifier f.zone = some (.valid key))
      (bounded : ZoneString.bounded key)
      (found : possible f.wall key candidate) (valid : validInstant candidate = true)
      (noMatch : ∀ c, possible f.wall key c → ∀ m, ¬ accepts f.wall c supplied m)
      (excluded : ISO.Bounds.fixedTime f.day f.clock key .reject (.numeric supplied) = none)

def denied (f : Fields) : Bool :=
  match interpret f with
  | some .invalidAnnotation | some .mismatch => true
  | _ => false

theorem rejected {f : Fields} (ok : denied f = true) : Rejected f := by
  unfold denied interpret at ok
  cases hr : f.ready <;> rw [hr] at ok
  · cases ok
  cases hd : ISO.numericOffset f.offset with
  | none => rw [hd] at ok;cases ok
  | some delta =>
    rw [hd] at ok
    cases hz : ZoneString.identifier f.zone with
    | none => rw [hz] at ok;cases ok
    | some v =>
      rw [hz] at ok
      cases v with
      | invalid e =>
        cases e <;> try cases ok
        exact .bad hd hz
      | valid key =>
        let ns := f.wall - ISO.Bounds.zoneNS key
        change (match fixed f delta key with
          | some .invalidAnnotation | some .mismatch => true | _ => false) = true at ok
        unfold fixed at ok
        by_cases good : validInstant ns = true
        · rw [ite_eq_left good] at ok
          by_cases same : ISO.Bounds.zoneNS key = delta
          · rw [ite_eq_left same] at ok;cases ok
          refine .clash hr hd hz (ZoneString.valid_identifier hz)
            ((unique _ _ _).mpr rfl) good ?_ ?_
          · exact fun _ h m accepted => same ((accepts_iff h m _).mp accepted)
          · exact ite_eq_right (Ne.symm same)
        · rw [ite_eq_right good] at ok;cases ok

end JsProof.Objects.Temporal.OffsetMismatch
