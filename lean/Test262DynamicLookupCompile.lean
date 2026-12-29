import Test262DynamicMetadata
import ObjectGlobalBinding
import ObjectCallbackFrames
import ObjectFunctionDispatch

/-! Function.call(receiver, text) prepares a single body string without
parameters. Body evaluation runs in the global environment and reads
names when the resulting function is invoked. Only projected fresh
Script identifiers outside the intrinsic and harness sets are visible. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open BoundInvocation (Input)
open Values (Datum Text)

inductive Target where
  | bare (x : String)
  | property (x : String)
  deriving Repr, Lean.ToExpr

structure Body where
  effect : Option (String × Datum)
  target : Target
  deriving Repr, Lean.ToExpr

def result : Input → Option Target
  | [.word "return",.word "this",.dot,.word x,.semi] => do
    guard (BoundInvocation.identifier x)
    return .property x
  | [.word "return",.word x,.semi] => do
    guard (BoundInvocation.identifier x)
    return .bare x
  | _ => none

def parseBody : Input → Option Body
  | .word "this" :: .dot :: .word x :: .eq :: ts => do
    guard (BoundInvocation.identifier x)
    let (v,.semi :: rest) ← BoundInvocation.scalar ts | none
    return ⟨some (x,v),← result rest⟩
  | ts => do return ⟨none,← result ts⟩

def literal (s : Text) : DynamicFunction.Argument :=
  ⟨.constant (.primitive (.literal (.text s))),[]⟩

def empty : DynamicFunction.Trace := ⟨[],[]⟩

theorem prepared (src : Text) : Objects.DynamicFunction.Prepared
    DynamicFunction.argument DynamicFunction.toText empty [literal src]
      (.ok ⟨[],src⟩,empty) :=
  DynamicFunction.converted_iff.mp rfl

def compile (src : Text) : Option Body := do
  let (.ok joined,_) ← DynamicFunction.converted empty [literal src] | none
  guard (DynamicFunction.allow joined)
  parseBody (← DynamicFunction.inner joined.body)

def Compiled (src : Text) (b : Body) : Prop :=
  Objects.DynamicFunction.Prepared DynamicFunction.argument DynamicFunction.toText
      empty [literal src] (.ok ⟨[],src⟩,empty) ∧
  DynamicFunction.allow ⟨[],src⟩ = true ∧
  ∃ ts, DynamicFunction.inner src = some ts ∧ parseBody ts = some b

theorem compile_iff {src b} : compile src = some b ↔ Compiled src b := by
  change (DynamicFunction.inner src >>= parseBody) = some b ↔ _
  constructor
  · intro ok
    exact ⟨prepared src,rfl,Objects.Assign.bind_some_iff.mp ok⟩
  · intro ok
    exact Objects.Assign.bind_some_iff.mpr ok.2.2

theorem restored {src b} (ok : Compiled src b) :
    ∃ ts, Runtime.Lex.Scanned false true (src.map Char.ofNat) ts ∧
      BoundInvocation.safeReturn ts = true ∧ parseBody (ts.map Runtime.Token.lexeme) = some b := by
  obtain ⟨_,_,input,lex,read⟩ := ok
  obtain ⟨_,inner⟩ := DescriptorScripts.guard_then.mp lex
  obtain ⟨ts,scan,lines,rfl⟩ := ForwardReceiver.restored inner
  exact ⟨ts,scan,lines,read⟩

end JsProof.Test262.DynamicLookup
