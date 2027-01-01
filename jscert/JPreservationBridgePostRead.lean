import JPreservationBridgePostSyntax

/-! Invert the Test262 parser. The list after an exit is retained and
    checked even though execution will never reach its first element. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}

def transferBlock : (xs : List Statement) →
    Option (Image (fun x : Arm × Jump => values x.1 ++ [Statement.jump x.2.kind]) xs)
  | [.jump (.stop none)] => some ⟨([],.stop),rfl⟩
  | [.jump (.next none)] => some ⟨([],.more),rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← transferBlock xs
    return ⟨(a.val::rest.val.1,rest.val.2),by (conv => lhs; rw [a.property,rest.property]); rfl⟩
  | _ => none

def transfer : (x : Statement) → Option (Image Transfer.statement x)
  | .jump (.stop none) => some ⟨.direct .stop,rfl⟩
  | .jump (.next none) => some ⟨.direct .more,rfl⟩
  | .choose (.literal (.bool true)) (.block yes) no => do
    let go ← transferBlock yes
    let other ← alternative no
    return ⟨.conditional (.positive other.val) go.val.1 go.val.2,
      by (conv => lhs; rw [go.property,other.property]); rfl⟩
  | .choose (.literal (.bool false)) yes (.block no) => do
    let go ← transferBlock no
    let other ← braced yes
    return ⟨.conditional (.negative other.val) go.val.1 go.val.2,
      by (conv => lhs; rw [go.property,other.property]); rfl⟩
  | _ => none

def Body.prepend (x : Constant) : Body → Body
  | .normal a => .normal (x::a)
  | .interrupt a j b => .interrupt (x::a) j b

theorem Body.prepend_items (x : Constant) (b : Body) :
    (b.prepend x).items = Statement.value x.value :: b.items := by
  cases b <;> rfl

def body : (xs : List Statement) → Option (Image Body.items xs)
  | [] => some ⟨.normal [],rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← body xs
    return ⟨rest.val.prepend a.val,by
      rw [Body.prepend_items]
      conv => lhs; rw [a.property,rest.property]⟩
  | x :: xs => do
    let j ← transfer x
    let tail ← arm xs
    return ⟨.interrupt [] j.val tail.val,by (conv => lhs; rw [j.property,tail.property]); rfl⟩

def trial : (xs : List Statement) → Option (Image Trial.items xs)
  | [.once [] (.block items)] => do
    let b ← body items
    return ⟨⟨[],b.val⟩,by (conv => lhs; rw [b.property]); rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← trial xs
    return ⟨⟨a.val::rest.val.prior,rest.val.body⟩,
      by (conv => lhs; rw [a.property,rest.property]); rfl⟩
  | _ => none

def inspect : (s : Completions.Flow.Script) → Option (Image Trial.flow s)
  | ⟨[],.none,.block items⟩ => do
    let p ← trial items
    return ⟨p.val,by (conv => lhs; rw [p.property]); rfl⟩
  | _ => none

def translate (strict : Bool) (src : Values.Text) : Option Trial := do
  let ts ← Completions.nested src
  let view ← Completions.Flow.read false strict ts
  let p ← inspect view
  guard (ts.map Runtime.Token.lexeme = p.val.source ∨
    ts.map Runtime.Token.lexeme = p.val.source ++ [.semi])
  return p.val

theorem translated {strict src p} (ok : translate strict src = some p) : Shared strict src p := by
  unfold translate at ok
  obtain ⟨ts,scan,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,read,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,eq⟩ := GeneratorMeta.unpack ok
  have same : pair.val = p := Option.some.inj eq
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scan,exactTokens,read.trans (congrArg some tree)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
