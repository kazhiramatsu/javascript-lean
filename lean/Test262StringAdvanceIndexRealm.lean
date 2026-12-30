import Test262StringAdvanceIndexPattern

/-! Use the existing standard String and RegExp prototypes. Global match and
replacement run the Unicode matcher. Split dispatches to its sticky clone. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

inductive Method where
  | matching
  | replace (replacement : Text)
  | split
  deriving Lean.ToExpr

def Method.kind : Method → RegExpProtocol.Kind
  | .matching => .matches
  | .replace _ => .replace
  | .split => .split

def Method.extra : Method → Objects.Value
  | .replace r => text r
  | _ => .undef

def Method.args (m : Method) (s : Text) (i : ObjectId) : Protocol.Input :=
  ⟨protocol m.kind,text s,.object i,m.extra⟩

def Method.allowed : Method → Bool
  | .replace r => Strings.allowed r
  | _ => true

def initial : Realm := ⟨StringProtocolOverride.initial,{}⟩

structure Frame where
  id : ObjectId
  literal : Literal
  code : Code
  scope : StringFlags.Scope

def Frame.instanceFor (x : Frame) : Instance := ⟨⟨x.id,x.code⟩,x.literal.flags⟩
def Frame.fragment (x : Frame) : RegExpParts.Literal :=
  ⟨x.literal.pattern,⟨x.code,x.literal.flags⟩⟩

def library (x : Frame) := RegExpUnicodeMatch.ops (some x.instanceFor) []
def cloneOps (x : Frame) := RegExpUnicodeSplit.ops (some x.instanceFor) x.fragment

def evaluate (x : Frame) (m : Method) (h : World) (arg : Objects.Value) :=
  match m with
  | .matching => Objects.RegExpMatches.run (library x) h (.object x.id) arg
  | .replace r => RegExpSubstitution.applyCall (library x) h (.object x.id) arg (text r)
  | .split => RegExpSplit.run (cloneOps x) h (.object x.id) arg .undef

def Evaluated (x : Frame) (m : Method) (h : World) (arg : Objects.Value)
    (out : Outcome State Objects.Value) : Prop := match m with
  | .matching => Objects.RegExpMatches.Executed (library x) h (.object x.id) arg out
  | .replace r => RegExpSubstitution.Applied (library x) h (.object x.id) arg (text r) out
  | .split => RegExpSplit.Applied (cloneOps x) h (.object x.id) arg .undef out

theorem evaluate_iff : evaluate x m h arg = some out ↔ Evaluated x m h arg out := by
  cases m <;> simp only [evaluate,Evaluated,Objects.RegExpMatches.run_iff,
    RegExpSubstitution.applied_iff,RegExpSplit.run_iff]

end JsProof.Test262.StringAdvanceIndex
