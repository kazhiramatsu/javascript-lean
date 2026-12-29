import Test262TypedPowerLimitReplace
import Test262TypedPowerLimitAllocate

/-!
Both profiles are diagnostics under a stated host power assumption.
The constructor case has no further numeric literals to check after
parsing. Its proof exposes the exact additional resource condition,
including a separate countermodel for a successful reservation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)
open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (toLength truncate limit)
set_option exponentiation.threshold 4096

def verify : Script → Bool
  | .replace xs cs => ready xs cs
  | .reserve _ => true

def Behavior (engine : Engine) : Script → Prop
  | .replace xs cs => Replacement engine xs cs
  | .reserve big =>
    (∀ flags : Features, flags.direct = [.passthrough]) ∧
    (∀ a, ArrayLike.All engine big a ↔ ArrayLike.Denied big a) ∧
    (∀ a, big = true → ArrayLike.All engine big a) ∧
    (∀ a : ArrayLike.Available, big = false → a .uint8 = true → ¬ ArrayLike.All engine big a)

def Passed (p : Script) :=
  Inputs 2 53 ∧ ∀ engine, ExactAt engine 2 53 → Behavior engine p

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  refine ⟨inputs,fun engine exactAt => ?_⟩
  cases p with
  | replace xs cs => exact replace exactAt ok
  | reserve big =>
    refine ⟨Features.only_passthrough,fun _ => ArrayLike.all_iff exactAt,?_,?_⟩
    · rintro a rfl
      exact ArrayLike.big_resource_independent exactAt a
    · rintro a rfl
      exact ArrayLike.resource_control exactAt a

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.TypedPowerLimit
