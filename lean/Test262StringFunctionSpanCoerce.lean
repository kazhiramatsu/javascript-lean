import Test262StringFunctionSpanBorrow

/-! Ordinary method lookup implements both conversion hints. In the
slice program, toString returns the same object and valueOf provides
the primitive. The substring program inherits the callable built-in.
The dynamically created function always inherits both conversions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

structure Display where
  declaredText : Text
  generatedText : Text

def text (s : Text) := Objects.Value.primitive (.text s)

def call (m : Segment) (s : Display) (value : Text) (h : World) (f r : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if f = .object intrinsic then
    if r = .object fn then some (.normal (text s.declaredText),h)
    else if r = .object (generated m) then some (.normal (text s.generatedText),h)
    else none
  else if f = .object valueFn then some (.normal (text value),h)
  else if m = .slice ∧ f = .object selfFn then some (.normal (.object fn),h)
  else StringCalls.call h f r args

def ops (m : Segment) (s : Display) (value : Text) : Strings.Ops State :=
  {StringCalls.ops with
    codec := {StringScripts.codec with parse := CallableNumeric.extended}
    conversion.callable := fun h f =>
      decide (f = .object intrinsic ∨ f = .object valueFn ∨ f = .object selfFn ∨
        f = .object fn ∨ f = .object (generated m)) || StringScripts.callable h f
    conversion.call := call m s value}

def Converts (m : Segment) (s : Display) (v : Text) (i : ObjectId)
    (hint : Conversion.Hint) (t : Text) :=
  Conversion.Exotic.Converts (ops m s v).conversion (ops m s v).toPrimitive
    (heap m) (some hint) (.object i) (.normal (text t),heap m)

theorem from_value (s : Display) (v : Text) :
    Converts .slice s v fn .number v ∧ Converts .slice s v fn .string v :=
  ⟨Conversion.Exotic.run_iff.mp rfl,Conversion.Exotic.run_iff.mp rfl⟩

theorem inherited (s : Display) (v : Text) :
    Converts .substring s v fn .string s.declaredText ∧
    Converts .substring s v (generated .substring) .number s.generatedText ∧
    Converts .slice s v (generated .slice) .string s.generatedText :=
  ⟨Conversion.Exotic.run_iff.mp rfl,Conversion.Exotic.run_iff.mp rfl,
    Conversion.Exotic.run_iff.mp rfl⟩

theorem toText (cast : Converts m s v i .string t) (allowed : Strings.allowed t = true) :
    Strings.toText (ops m s v) (heap m) (.object i) = some (.normal t,heap m) := by
  apply Strings.coerce_iff.mpr
  apply Strings.Coerced.value cast
  change (if Strings.allowed t then some (Objects.Completion.normal t) else none) = _
  rw [allowed]
  rfl

theorem toNaN (cast : Converts m s v i .number t)
    (invalid : CallableNumeric.extended t = some .nan) :
    Strings.toNumber (ops m s v) (heap m) (.object i) = some (.normal .nan,heap m) := by
  apply Strings.coerce_iff.mpr
  apply Strings.Coerced.value cast
  change (CallableNumeric.extended t).map Objects.Completion.normal = _
  rw [invalid]
  rfl

end JsProof.Test262.StringFunctionSpan
