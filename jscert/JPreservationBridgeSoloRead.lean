import JPreservationBridgeSolo

/-!
Recover the exact statement from the direct-eval parser. The second
token check rules out alternatives that collapse to the same tree.
The parser separately checks line terminators after a break.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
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


def divided : (xs : List Statement) →
    Option (Image (fun a : Arm × Arm => (values a.1 ++ [stopHere]) ++ values a.2) xs)
  | .jump (.stop (some "test262id")) :: xs => do
    let b ← arm xs
    return ⟨([],b.val),by (conv => lhs; rw [b.property]); rfl⟩
  | .value v :: xs => do
    let x ← constant v
    let rest ← divided xs
    return ⟨(x.val::rest.val.1,rest.val.2),by (conv => lhs; rw [x.property,rest.property]); rfl⟩
  | _ => none

def solo (key : Binder) : (x : Statement) → Option (Image Solo.statement x)
  | .choose (.literal v) .blank .blank => do
    let x ← constant v
    return ⟨.emptyIf x.val,by (conv => lhs; rw [x.property]); rfl⟩
  | .label "test262id" (.value v) => do
    let x ← constant v
    return ⟨.labeled x.val,by (conv => lhs; rw [x.property]); rfl⟩
  | .label "test262id" (.block xs) => do
    let pair ← divided xs
    return ⟨.leave pair.val.1 pair.val.2,by (conv => lhs; rw [pair.property]); rfl⟩
  | other => do
    let p ← construct key other
    return ⟨.single p.val,p.property⟩

def inspectSolo (key : Binder) : (s : Completions.Flow.Script) → Option (Image Solo.flow s)
  | ⟨[],.none,.block [x]⟩ => do
    let q ← solo key x
    return ⟨q.val,by (conv => lhs; rw [q.property]); rfl⟩
  | _ => none

def soloTranslate (strict : Bool) (src : Values.Text) : Option Solo := do
  let ts ← Completions.nested src
  let view ← Completions.Flow.read false strict ts
  let q ← inspectSolo (keyOf ts) view
  guard (ts.map Runtime.Token.lexeme = q.val.source)
  return q.val

def SharedSolo (strict : Bool) (src : Values.Text) (q : Solo) :=
  ∃ ts, Completions.nested src = some ts ∧ ts.map Runtime.Token.lexeme = q.source ∧
    Completions.Flow.read false strict ts = some q.flow

theorem solo_translated {strict src q}
    (ok : soloTranslate strict src = some q) : SharedSolo strict src q := by
  unfold soloTranslate at ok
  obtain ⟨ts,scan,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,read,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,eq⟩ := GeneratorMeta.unpack ok
  have same : pair.val = q := Option.some.inj eq
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scan,exactTokens,read.trans (congrArg some tree)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
