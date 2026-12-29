import ObjectBaseCall
import Test262DynamicLookup

/-! The constructor receives only literal string arguments. Preparation
separates the formal list and body. A lexical pass checks each one in
isolation before any activation is evaluated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicConstruction
open DynamicFunction (Form Scalar)
open BoundInvocation (Input Reader)
open Values (Text)

inductive Atom where
  | value (s : Scalar)
  | name (x : String)
  deriving Repr, Lean.ToExpr

structure Expression where
  left : Atom
  right : Option Atom
  deriving Repr, Lean.ToExpr

structure Frame where
  binding : String
  init : Expression
  field : String
  stored : Expression
  returned : Expression
  deriving Repr, Lean.ToExpr

structure Code where
  formals : List String
  frame : Frame
  deriving Repr, Lean.ToExpr

structure Build where
  mode : Form
  args : List Text
  deriving Repr, Lean.ToExpr

def scalar : Reader Scalar
  | .number n :: ts => some (.natural n,ts)
  | ts => do
    let (v,rest) ← BoundInvocation.scalar ts
    return (.literal v,rest)

def atom (ts : Input) : Option (Atom × Input) := do
  if let some (s,rest) := scalar ts then return (.value s,rest)
  let .word x :: rest := ts | none
  guard (BoundInvocation.identifier x)
  return (.name x,rest)

def expression (ts : Input) : Option (Expression × Input) := do
  let (a,rest) ← atom ts
  match rest with
  | .semi :: tail => return (⟨a,none⟩,tail)
  | .plus :: more =>
    let (b,.semi :: tail) ← atom more | none
    return (⟨a,some b⟩,tail)
  | _ => none

def body : Input → Option Frame
  | .word "var" :: .word x :: .eq :: ts => do
    let (init,.word "this" :: .dot :: .word field :: .eq :: next) ← expression ts | none
    guard (BoundInvocation.identifier field)
    let (stored,.word "return" :: last) ← expression next | none
    let (ret,[]) ← expression last | none
    return ⟨x,init,field,stored,ret⟩
  | _ => none

def readSource (src : Objects.DynamicFunction.Source) : Option Code := do
  let params ← DynamicFunction.simpleNames (← DynamicFunction.inner src.parameters)
  let frame ← body (← DynamicFunction.inner src.body)
  guard (BoundInvocation.distinct (frame.binding :: params))
  return ⟨params,frame⟩

def compile (b : Build) : Option Code := do
  let (.ok src,_) ← DynamicFunction.converted DynamicLookup.empty
    (b.args.map DynamicLookup.literal) | none
  guard (DynamicFunction.allow src)
  let c ← readSource src
  let _ ← FunctionInstance.resolves DynamicFunction.base (DynamicFunction.target b.mode)
    DescriptorScripts.prototypeKey FunctionGate.proto
  return c

def Compiled (b : Build) (c : Code) : Prop :=
  DynamicFunction.target b.mode = FunctionGate.functionId ∧
  FunctionInstance.resolves DynamicFunction.base (DynamicFunction.target b.mode)
    DescriptorScripts.prototypeKey FunctionGate.proto = some DynamicFunction.base ∧
  ∃ src t, Objects.DynamicFunction.Prepared DynamicFunction.argument DynamicFunction.toText
    DynamicLookup.empty (b.args.map DynamicLookup.literal) (.ok src,t) ∧
    DynamicFunction.allow src = true ∧ readSource src = some c

theorem compiled {b c} (ok : compile b = some c) : Compiled b c := by
  obtain ⟨⟨out,t⟩,step,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases out with
  | abrupt => cases rest
  | ok src =>
    obtain ⟨allowed,tail⟩ := DescriptorScripts.guard_then.mp rest
    obtain ⟨f,source,done⟩ := Objects.Assign.bind_some_iff.mp tail
    obtain ⟨_,_,eq⟩ := Objects.Assign.bind_some_iff.mp done
    cases eq
    exact ⟨DynamicFunction.ordinary_target _,by rw [DynamicFunction.ordinary_target];rfl,
      _,_,DynamicFunction.converted_iff.mp step,allowed,source⟩

theorem separated {src c} (ok : readSource src = some c) :
    ∃ ps bs, DynamicFunction.inner src.parameters = some ps ∧
      DynamicFunction.simpleNames ps = some c.formals ∧
      DynamicFunction.inner src.body = some bs ∧ body bs = some c.frame ∧
      BoundInvocation.distinct (c.frame.binding :: c.formals) = true := by
  obtain ⟨_,p,r⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,f,r⟩ := Objects.Assign.bind_some_iff.mp r
  obtain ⟨_,b,r⟩ := Objects.Assign.bind_some_iff.mp r
  obtain ⟨_,w,r⟩ := Objects.Assign.bind_some_iff.mp r
  obtain ⟨distinct,eq⟩ := DescriptorScripts.guard_then.mp r
  cases eq
  exact ⟨_,_,p,f,b,w,distinct⟩

end JsProof.Test262.DynamicConstruction
