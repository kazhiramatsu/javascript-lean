import ObjectDateEnglishText
import ObjectDateCanonical

/-! Date.parse says "should" for native display strings on a whole
second. Keep a separate model parameter for that recommendation.
The agreement assumption applies only to actual Date displays which
the independent four-digit English reader consumes. A concrete
extension witnesses consistency of the assumption for every name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Objects.Dates.English
open Display (Style)
open Values (Text Number)

def classify : Text → Style
  | _::_::_::44::_ => .universal
  | _ => .full

def decode (s : Text) := parse (classify s) s

structure Host where
  name : Int → Option Text
  native : Text → Number

def Agrees (p : Host) : Prop :=
  ∀ m n s ms, (m = .full ∨ m = .universal) → (Epoch.finite n).Valid →
    Display.render m (p.name n) (.finite n) = some s → decode s = some ms →
    p.native s = .ofInt ms

def nativeReader (s : Text) := ((decode s).map Number.ofInt).getD .nan

theorem admits (names : Int → Option Text) : Agrees ⟨names,nativeReader⟩ := by
  intro m n s ms _ _ _ hit
  change nativeReader s = _
  rw [nativeReader,hit];rfl

def epoch : Epoch := .finite 0
def origin : Display.Fields :=
  (Display.fields 0).getD ⟨[],[],[],[],[]⟩

def display (tz : Option Text) (m : Style) := Display.spell origin tz m

theorem original : Display.fields 0 = some origin := by rfl

theorem local_display {tz : Option Text} (valid : Text.Representable (display tz .full)) :
    Display.render .full tz epoch = some (display tz .full) := by
  rw [epoch,Display.render,original]
  change (if Strings.allowed (display tz .full) then some (display tz .full) else none) = _
  rw [ite_eq_left (Strings.allowed_iff.mpr valid)]

theorem utc_display (tz : Option Text) :
    Display.render .universal tz epoch = some (display none .universal) := by rfl

theorem local_round (tz : Option Text) : decode (display tz .full) = some 0 := by
  have same : classify (display tz .full) = .full := rfl
  have prefixEq : (display tz .full).take 33 = (display none .full).take 33 := rfl
  rw [decode,same,local_tail prefixEq]
  rfl

theorem utc_round : decode (display none .universal) = some 0 := by rfl

theorem beforeOrigin :
    decode (Temporal.Options.ascii "Wed, 31 Dec 1969 23:59:59 GMT") = some (-1000) ∧
    decode (Temporal.Options.ascii "Thu, 31 Dec 1969 23:59:59 GMT") = none :=
  ⟨rfl,rfl⟩

end JsProof.Objects.Dates.English
