import ObjectTemporalBounds
import ObjectTemporalClockLaw

/-!
Temporal §§11.1.8 and 13.38. Preserve the offset spelling until the
annotation has been examined. Explicit seconds disqualify an offset as
a standalone time zone even if they represent exactly zero nanoseconds.
This is a partial recognizer. Unsupported strings must not become
successful RangeError assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.ZoneString
open Values

abbrev Zone := Option Int

inductive Fault where
  | empty | missing | minusZero | subminute
  deriving Lean.ToExpr, DecidableEq

inductive Verdict where
  | invalid (why : Fault)
  | valid (zone : Zone)
  deriving Lean.ToExpr, DecidableEq

def two (n : Nat) : Text := [48 + n / 10,48 + n % 10]

def label : Zone → Text
  | none => ISO.utcId
  | some m => [if m < 0 then 45 else 43] ++ two (m.natAbs / 60) ++ [58] ++ two (m.natAbs % 60)

def minutes (v : Zone) := v.getD 0
abbrev bounded (v : Zone) := (minutes v).natAbs < 1440

def seconds (s : Text) : Option Unit := do
  -- An offset containing a seconds component cannot be a minute
  -- identifier. Include :60, which isn't an offset clock second either.
  let (_,rest) ← ISO.sign s
  let (_,rest) ← ISO.two rest
  let tail ← match rest with
    | 58::xs => do
      let (_,58::more) ← ISO.two xs | none
      pure more
    | xs => do
      let (_,more) ← ISO.two xs
      pure more
  let (_,rest) ← ISO.two tail
  let (_,[]) ← ISO.fraction rest | none
  return ()

def identifier (s : Text) : Option Verdict := do
  if s.map ISO.lowerASCII == [117,116,99] then return .valid none
  if let some n := ISO.zoneOffset s then
    guard (bounded (some n))
    return .valid (some n)
  if (seconds s).isSome then return .invalid .subminute
  none

def select (raw : Text) (annotation : Option Text) : Option Verdict :=
  match annotation with
  | some token => identifier token
  | none =>
    match raw with
    | [] => some (.invalid .missing)
    | [90] | [122] => some (.valid none)
    | _ => identifier raw

def split (s : Text) : Option (Text × Option Text) := do
  let raw := s.takeWhile (· != 91)
  match s.drop raw.length with
  | [] => return (raw,none)
  | 91::tail =>
    let 93::rev := tail.reverse | none
    let key := rev.reverse
    guard (!key.isEmpty && !key.contains 91 && !key.contains 93)
    return (raw,some key)
  | _ => none

def parts (s : Text) : Option (Text × Option Text) := do
  let (_,sep::tail) ← ISO.date s | none
  guard (sep = 84 ∨ sep = 116 ∨ sep = 32)
  let (_,rest) ← ISO.clock true tail
  let (raw,key) ← split rest
  let _ ← ISO.offset raw
  return (raw,key)

def early : Text → Option Fault
  | [] => some .empty
  | 45::48::48::48::48::48::48::45::_ => some .minusZero
  | _ => none

def parse (s : Text) : Option Verdict :=
  match early s with
  | some e => some (.invalid e)
  | none =>
    match parts s with
    | none => identifier s
    | some (raw,key) => select raw key

theorem annotated (raw key : Text) : select raw (some key) = identifier key := rfl

theorem zero_is_not_utc : label (some 0) ≠ label none := by decide

theorem valid_identifier {v : Zone} {s : Text} (hit : identifier s = some (.valid v)) :
    bounded v := by
  unfold identifier at hit
  split at hit
  · cases hit; decide
  split at hit
  · rename_i n _
    by_cases h : bounded (some n)
    · rw [show guard (bounded (some n)) = (some () : Option Unit) from ite_eq_left h] at hit
      cases hit
      exact h
    · rw [show guard (bounded (some n)) = (none : Option Unit) from ite_eq_right h] at hit
      cases hit
  · split at hit <;> cases hit

theorem selected {raw key v} (hit : select raw key = some (.valid v)) : bounded v := by
  cases key with
  | some x => exact valid_identifier (s := x) hit
  | none =>
    unfold select at hit
    dsimp only at hit
    split at hit
    · cases hit
    · cases hit; decide
    · cases hit; decide
    · exact valid_identifier hit

theorem accepted {s v} (hit : parse s = some (.valid v)) : bounded v := by
  unfold parse at hit
  split at hit
  · cases hit
  split at hit
  · exact valid_identifier hit
  · exact selected hit

theorem subminute_zero : parse [45,48,55,58,48,48,58,48,48] =
    some (.invalid .subminute) := by decide

theorem compact_ok : parse [45,48,55,48,48] = some (.valid (some (-420))) := by decide

end JsProof.Objects.Temporal.ZoneString
