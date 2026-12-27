import Test262StringTrimHook
import Test262StringOverride

/-! The observable result of Function.prototype.toString is a string
on both callable branches in ECMA-262 (2025) §20.2.3.5. Treat the
actual returned text as universally quantified. No syntactic spelling
of an implementation-defined NativeFunction is assumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringFunctionText
open Objects
open StringScripts (World State proto)
open Values (Text)
open BoxedBrand (link)

def functionPrototype :=
  proto 0 [(Conversion.toStringKey,link 39),(StringTrim.call.key,link StringTrim.call.id)]

def start : World :=
  let h := StringTrim.initial.setNode 34 functionPrototype
  {h with nodes := h.nodes ++ [proto 34]}

def allocation := StringOverride.declare start
abbrev fn := allocation.1
abbrev prototype := allocation.2.1
abbrev heap := allocation.2.2

def call (source : Text) (h : World) (f recv : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if f = .object 39 then
    if recv = .object fn then some (.normal (.primitive (.text source)),h) else none
  else StringCalls.call h f recv args

def ops (source : Text) : Strings.Ops State :=
  {StringCalls.ops with
   conversion.callable := fun h f =>
     decide (f = .object 39) || decide (f = .object fn) || StringScripts.callable h f
   conversion.call := call source}

theorem allocated : StringOverride.Declared start fn prototype heap :=
  StringOverride.declared rfl

theorem callable (s : Text) :
    (ops s).conversion.callable heap (.object fn) = true ∧
    Get StringScripts.getter heap fn Conversion.toStringKey (.object fn) 3
      (.normal (.object 39),heap) ∧
    (ops s).conversion.call heap (.object 39) (.object fn) [] =
      some (.normal (.primitive (.text s)),heap) :=
  ⟨rfl,get_iff.mpr rfl,rfl⟩

theorem dispatched {s : Text} (valid : Text.Representable s) :
    StringTrim.Dispatched (ops s) heap fn 39 s heap :=
  ⟨heap,heap,rfl,get_iff.mp (callable s).2.1,rfl,(callable s).2.2,valid⟩

end JsProof.Test262.StringFunctionText
