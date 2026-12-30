import Test262StringProtocolOverride
import Test262StringNormalArgumentSplit
import Test262StringSplitProbeArguments
import Test262RegExpTemplateFactory

/-! Ordinary literal arguments are evaluated from left to right. Each
method takes its declared parameters from the evaluated list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringUnusedFlags
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)
open RegExpTemplate (Frame library)
open StringProtocolOverride (site missing)

inductive Method where
  | find | locate | change
  deriving Lean.ToExpr

def Method.kind : Method → RegExpProtocol.Kind
  | .find => .matches
  | .locate => .search
  | .change => .replace

inductive Input where
  | regex (locate : Bool) (q : Text)
  | replace (q r : Text)
  deriving Lean.ToExpr

def Input.required : Input → List Text
  | .regex _ q => [q]
  | .replace q r => [q,r]

def Input.method : Input → Method
  | .regex false _ => .find
  | .regex true _ => .locate
  | .replace _ _ => .change

def expressions (xs : List Text) : List StringSplitProbe.Expr :=
  xs.map fun s => .literal (.text s)

def values (xs : List Text) := StringSplitProbe.arguments (expressions xs)

def parameters : Method → List Objects.Value → Option Input
  | .find,.primitive (.text q)::_ => some (.regex false q)
  | .locate,.primitive (.text q)::_ => some (.regex true q)
  | .change,.primitive (.text q)::.primitive (.text r)::_ => some (.replace q r)
  | _,_ => none

theorem acquired (a : Input) (extra : List Text) (h : World) :
    StringCalls.Arguments ((expressions (a.required ++ extra)).map StringSplitProbe.Expr.code)
      h (values (a.required ++ extra)) h ∧
    parameters a.method (values (a.required ++ extra)) = some a := by
  refine ⟨StringSplitProbe.evaluated _ _,?_⟩
  cases a with
  | regex b _ => cases b <;> rfl
  | replace => rfl

def tag (locate : Bool) : RegExpProtocol.Kind := if locate then .search else .matches

def hook (locate : Bool) (x : Frame) : Lookup := ⟨x.id,(tag locate).key,.object (tag locate).index⟩

end JsProof.Test262.StringUnusedFlags
