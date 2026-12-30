import Test262TemporalOffsetTypesConversion
import ObjectStringCreation
import Test262BigIntWidthInputs
import Test262NumberText

/-!
Check template substitutions before assert.throws is entered. The
nested loop uses String(offset), including the special case of a
Symbol without a description. Plain interpolation cannot use it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

def codec : Strings.Codec := ⟨NumberText.render,BigIntWidth.decimal,NumericText.toNumber⟩

def fits (x : Text) := decide (x.length ≤ 65536)
def labelOK : Sample → Bool
  | .scalar d => match codec.asText (.primitive d) with
    | some (.normal x) => fits x
    | _ => false
  | _ => true

def approved (p : Program) := check p && p.offsets.all labelOK

def Labelable (v : V) : Prop :=
  ∀ d, v = .primitive d → ∃ x, codec.asText v = some (.normal x) ∧ fits x = true

theorem possibleLabel {sample : Sample} (made : Make r w sample v t)
    (ok : labelOK sample = true) : Labelable v := by
  cases made with
  | scalar =>
    rename_i d
    intro _ _
    rw [labelOK] at ok
    cases eq : codec.asText (.primitive d) with
    | none => rw [eq] at ok; cases ok
    | some c =>
      rw [eq] at ok
      cases c with
      | normal x => exact ⟨_,rfl,ok⟩
      | _ => cases ok
  | symbol | empty | duration => intro d eq; cases eq

inductive Label (w : World S) (r : Realm) (nested : Bool) : V → Prop where
  | primitive {d x} : codec.asText (.primitive d) = some (.normal x) → fits x = true →
      Label w r nested (.primitive d)
  | symbol {n} : nested = true → (∀ ops : Strings.Ops S,
      Strings.Creation.convert ops w.heap false (.supplied (.symbol n) none) =
        some (.normal (ascii "Symbol()"),w.heap)) → Label w r nested (.symbol n)
  | object {id printer : ObjectId} : nested = true → TemporalWrong.Printable w r printer →
      (∀ call, Conversion.Exotic.FromObject (TemporalWrong.display printer call)
        1 w.heap id (some .string) (.normal plainText,w.heap)) → Label w r nested (.object id)

theorem label {nested : Bool} (h : Home r te fn b w) (bad : Rejected w r nested v)
    (good : Labelable v) : Label w r nested v := by
  cases bad with
  | direct eq sym =>
    cases v with
    | primitive d =>
      obtain ⟨_,hit,ok⟩ := good d rfl
      exact .primitive hit ok
    | object => cases eq
    | symbol n =>
      refine .symbol (sym n rfl) (fun ops => ?_)
      exact (Strings.Creation.symbol_split (d := none) ops w.heap n
        (Strings.allowed_iff.mp (by rfl))).1
  | empty yes node =>
    obtain ⟨_,printable⟩ := h.printable
    exact .object yes printable (TemporalWrong.plainPrint printable node.1 rfl rfl rfl rfl)

end JsProof.Test262.TemporalOffsetTypes
