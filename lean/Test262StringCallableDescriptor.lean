import Test262StringReplacerProperty
import Test262StringCast

/-! An ordinary replacement function has its own nonwritable
toString. The two zero-initialized counters use internal names after
the parser has checked distinct binding identities. A hypothetical
ToString of the function increments the second counter and throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCallable
open Objects
open Values (Text)
open StringScripts (State World proto)
open Conversion (toStringKey)
open StringPoison (Frame)

def fn : ObjectId := 36
def blocked : ObjectId := 38

def zero (name : String) : StringScripts.Binding :=
  ⟨name,.primitive (.number .posZero),true⟩

def start : Frame :=
  let h := (StringFlags.initial.heap.allocate (proto 0)).2
  {realm := ⟨{h with extra.locals := [zero "poisoned",zero "called"]},{}⟩}

def base : World :=
  (StringReplacer.pair start.heap).2.2.setNode fn
    (proto 0 [(toStringKey,.data (.object blocked) false false false)])

theorem installed :
    StringFlags.initial.heap.node fn = none ∧
    start.heap.node fn = some (proto 0) ∧
    StringReplacer.Installed start fn toStringKey blocked (start.put base) ∧
    base.extra.ticks = [] ∧ base.extra.read "called" = some (.primitive (.number .posZero)) ∧
    base.extra.read "poisoned" = some (.primitive (.number .posZero)) :=
  ⟨rfl,rfl,StringReplacer.installed rfl,rfl,rfl,rfl⟩

structure Body where
  result : Text
  reason : Text
  deriving Lean.ToExpr, Repr

def registry (b : Body) : StringCast.Registry :=
  [(fn,⟨some "called",.value (.text b.result)⟩),
   (blocked,⟨some "poisoned",.message b.reason⟩)]

def ops (b : Body) := StringCast.ops (registry b)
def library (b : Body) := (ops b).strings
def text (s : Text) := Objects.Value.primitive (.text s)

def thrown := {base with extra.ticks := ["poisoned"]}

theorem hypothetical (b : Body) :
    let lib := library b
    lib.conversion.callable base (.object fn) = true ∧
    Get StringScripts.getter base fn toStringKey (.object fn) 3
      (.normal (.object blocked),base) ∧
    Strings.Coerced lib base (.object fn) .string lib.codec.asText
      (.throwValue (text b.reason),thrown) ∧
    thrown.extra.count "called" = 0 ∧ thrown.extra.count "poisoned" = 1 :=
  ⟨rfl,get_iff.mpr rfl,Strings.coerce_iff.mp rfl,rfl,rfl⟩

def job (s q : Text) : Strings.Functional.Job := ⟨.object fn,s,q⟩

theorem invoked (b : Body) (h : World) (args : List Objects.Value) :
    (library b).conversion.call h (.object fn) .undef args =
      StringCast.applyMethod ⟨some "called",.value (.text b.result)⟩ h := rfl

end JsProof.Test262.StringCallable
