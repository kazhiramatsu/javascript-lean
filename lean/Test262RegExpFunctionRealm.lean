import Test262RegExpCursor
import Test262StringTrimHook
import Test262StringOverrideRealm

/-! Function.prototype.toString with the default
HostHasSourceTextAvailable policy. One declared function has the
recorded source slot. No user function body is invoked. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFunction
open Objects
open Values (Text)
open RegExpIterator (functionPrototype)
open StringScripts (World State proto getter)
open StringFactory (keys)
open Objects.Strings

def methodId := RegExpCursor.initial.nodes.length

def initial : World :=
  let h := RegExpCursor.initial
  let base := (h.node functionPrototype).getD {}
  let t := h.setNode functionPrototype (base.put Conversion.toStringKey (BoxedBrand.link methodId))
  (t.allocate (proto functionPrototype)).2

def built := Factory.declare keys 0 initial
abbrev fn := built.1
abbrev parent := built.2.1

def functionNode := {(Factory.functionNode keys parent) with prototype := some functionPrototype}

def prepared := built.2.2.setNode fn functionNode

theorem linked :
    initial.node fn = none ∧ fn ≠ parent ∧ prepared.node fn = some functionNode ∧
    prepared.node parent = some (Factory.prototypeNode keys 0 fn) ∧
    Factory.Read getter keys prepared fn parent prepared ∧
    Get getter prepared fn Conversion.toStringKey (.object fn) 3
      (.normal (.object methodId),prepared) :=
  ⟨rfl,by decide,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def invoke (source : Text) (h : World) (method recv : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if method = .object methodId then
    if recv = .object fn then some (.normal (.primitive (.text source)),h) else none
  else StringCalls.call h method recv args

def ops (source : Text) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
   strings.conversion.callable := fun h f =>
     decide (f = .object methodId) || decide (f = .object fn) || StringScripts.callable h f
   strings.conversion.call := invoke source}

theorem source_text (source : Text) (h : World) :
    (ops source).strings.conversion.callable h (.object fn) = true ∧
    (ops source).strings.conversion.call h (.object methodId) (.object fn) [] =
      some (.normal (.primitive (.text source)),h) := ⟨rfl,rfl⟩

end JsProof.Test262.RegExpFunction
