import ObjectRegExpEvalLine
import Test262RegExpInvalidRealm

/-! The direct eval and SyntaxError constructor belong to the
calling realm. A catch handler inspects the prototype chain while
assert.throws reads the inherited constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLine
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolved)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName syntaxPath)
open StringScripts (World proto)

def intrinsic := RegExpInvalid.initial.nodes.length
def initial : World :=
  let h := RegExpInvalid.initial
  let root := (h.node globalId).getD {}
  let patched := h.setNode globalId (root.put (key "eval") (BoxedBrand.link intrinsic))
  (patched.allocate (proto functionPrototype)).2

inductive Route where
  | catches (expected : Bool)
  | throws
  deriving Lean.ToExpr

def before : Route → World
  | .catches _ => initial
  | .throws => (initial.allocate (proto functionPrototype)).2

def error (r : Route) := (before r).allocate (RegExpFault.fault syntaxPrototype)
def evalName : Lookup := ⟨globalId,key "eval",.object intrinsic⟩

def Prepared : Route → Prop
  | .catches _ => True
  | .throws => syntaxName.Read initial ∧
    initial.node initial.nodes.length = none ∧
    (before .throws).node initial.nodes.length = some (proto functionPrototype)

def caught : Route → Bool
  | .catches b => b
  | .throws => true

def Observed (r : Route) : Prop :=
  let (i,t) := error r
  match r with
  | .catches b => Resolved t syntaxPath ∧ Reach t i syntaxPrototype ∧ b = true
  | .throws => (Lookup.mk i (key "constructor") (.object syntaxCtor)).Read t

theorem prepared (r : Route) : Prepared r ∧ evalName.Read (before r) := by
  cases r with
  | catches => exact ⟨trivial,Lookup.read rfl⟩
  | throws => exact ⟨⟨Lookup.read rfl,rfl,rfl⟩,Lookup.read rfl⟩

theorem observed (ok : caught r = true) : Observed r := by
  cases r with
  | catches b =>
    let a := error (.catches b)
    exact ⟨resolved rfl,(Lineage.contains_iff (h:=a.2) (i:=a.1)
      (j:=syntaxPrototype) (b:=true) rfl).mp rfl,ok⟩
  | throws => exact Lookup.read rfl

end JsProof.Test262.RegExpLine
