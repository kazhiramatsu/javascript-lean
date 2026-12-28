import ObjectRegExpOverrideRules
import Test262RegExpKindRealm

/-! Empty objects, small integers and literal strings as explicit
flags. Evaluate the flag expression once, after the inner RegExp.
The resulting value cannot trigger constructor identity reuse. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOverride
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpCoercion (syntaxCtor syntaxPrototype syntaxName)
open RegExpKind (hasFn hasKey intrinsic)
open RegExpMatch (Lookup)

inductive Argument where
  | text (s : Text)
  | number (n : Nat)
  | emptyObject
  deriving Repr, Lean.ToExpr

def evaluate (h : World) : Argument → Objects.Value × World
  | .text s => (.primitive (.text s),h)
  | .number n => (.primitive (.number (.ofNat n)),h)
  | .emptyObject => StringScripts.fresh h (StringScripts.proto 0)

def simple : Argument → StringScripts.Simple
  | .text s => .atom (.datum (.text s))
  | .number n => .atom (.datum (.number (.ofNat n)))
  | .emptyObject => .bare false

theorem evaluated (h : World) (a : Argument) :
    StringScripts.simple (simple a) h = some (evaluate h a) ∧
    (evaluate h a).1 ≠ Objects.Value.undef ∧
    ∀ i o, h.node i = some o → (evaluate h a).2.node i = some o := by
  cases a with
  | text | number => exact ⟨rfl,(by intro eq;cases eq),fun _ _ hit => hit⟩
  | emptyObject =>
    exact ⟨rfl,(by intro eq;cases eq),fun _ _ hit => Heap.allocate_preserves hit _⟩

def capabilities : IntrinsicVerify.Capabilities where
  callable i := i == syntaxCtor || intrinsic.callable i
  constructor i := i == syntaxCtor || intrinsic.constructor i
  lawful i yes := by
    cases eq : (i == syntaxCtor) with
    | true => rfl
    | false =>
      rw [eq] at yes
      exact intrinsic.lawful i yes

def path : List Lookup :=
  [syntaxName,⟨syntaxCtor,hasKey,.object hasFn⟩,
    ⟨syntaxCtor,RegExpConstructor.protoKey,.object syntaxPrototype⟩]

theorem callable : capabilities.callable hasFn = true ∧ capabilities.callable syntaxCtor = true :=
  ⟨rfl,rfl⟩

def observe (h : World) (i : ObjectId) :=
  RegExpMatch.resolve h path && decide (Lineage.contains h i syntaxPrototype = some true)

def Caught (h : World) (i : ObjectId) :=
  RegExpMatch.Resolved h path ∧ capabilities.callable hasFn = true ∧
  capabilities.callable syntaxCtor = true ∧ Reach h i syntaxPrototype

theorem caught (ok : observe h i = true) : Caught h i := by
  obtain ⟨reads,hit⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨RegExpMatch.resolved reads,callable.1,callable.2,
    (Lineage.contains_iff (of_decide_eq_true hit)).mp rfl⟩

end JsProof.Test262.RegExpOverride
