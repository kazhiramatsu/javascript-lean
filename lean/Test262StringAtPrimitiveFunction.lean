import Test262CallableNumeric
import Test262StringFunctionText

/-! Function.prototype.toString (§20.2.3.5) returns the expression
source or a NativeFunction spelling. A parameter list in either
grammar contains the U+0028 terminal. Quantify over every text
retaining this token, regardless of comments, names and spacing. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.StringAtPrimitive
open Objects
open Values (Datum Text)
open StringScripts (World State)
open StringFunctionText (start fn heap)
open CallableNumeric (Marked)

def method := StringCalls.Method.position (.one .atIndex)
def string (s : Text) := Objects.Value.primitive (.text s)

def ops (source : Text) : Strings.Ops State :=
  {StringFunctionText.ops source with
    codec := {StringScripts.codec with parse := CallableNumeric.extended}}

theorem callee (s : Text) : StringCalls.Lookup start method (string s) start :=
  StringCalls.looked rfl

theorem expression (source : Text) :
    Conversion.Exotic.Converts (ops source).conversion (ops source).toPrimitive
      heap (some .number) (.object fn) (.normal (string source),heap) :=
  Conversion.Exotic.run_iff.mp rfl

theorem callable_nan (mark : Marked source) :
    Strings.Coerced (ops source) heap (.object fn) .number
      (ops source).codec.asNumber (.normal .nan,heap) := by
  apply Strings.Coerced.value (expression source)
  change (CallableNumeric.extended source).map Objects.Completion.normal = _
  rw [CallableNumeric.parenthesis mark]
  rfl

theorem primitive (valid : Strings.allowed s = true) (source : Text) :
    Strings.Coerced (ops source) heap (string s) .string
      (ops source).codec.asText (.normal s,heap) := by
  apply Strings.Coerced.value (Conversion.Exotic.run_iff.mp rfl)
  change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
  rw [valid]
  rfl

def headUnit (s : Text) := Strings.Point.atIndex.answer s (.natural 0)

def events (s : Text) : List Strings.Event :=
  [.text (string s) (.normal s),.number (.object fn) (.normal .nan)]

theorem callable_at (valid : Strings.allowed s = true) (mark : Marked source) :
    Strings.Executes (ops source) heap (method.plan (string s) [.object fn])
      ⟨.normal (headUnit s),heap,events s⟩ := by
  apply Strings.Executes.next (r:=.text (string s)) (a:=s)
    (k:=fun value => Strings.Plan.ask (.number (.object fn))
      (Strings.Position.after (.one .atIndex) [.object fn] value))
    (out:=⟨.normal (headUnit s),heap,[.number (.object fn) (.normal .nan)]⟩)
    (primitive valid source)
  apply Strings.Executes.next (r:=.number (.object fn)) (a:=Values.Number.nan)
    (out:=⟨.normal (headUnit s),heap,[]⟩)
    (k:=Strings.Position.after (.one .atIndex) [.object fn] s) (callable_nan mark)
  exact .done

end JsProof.Test262.StringAtPrimitive
