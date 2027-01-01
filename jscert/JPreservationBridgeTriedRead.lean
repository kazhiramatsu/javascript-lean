import JPreservationBridgeTriedSyntax

/-!
The Flow syntax identifies the body and the two transfers. The second
pass checks every token, including the otherwise erased var placement
and catch binder. This decoder deliberately requires the name e there.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


open Posted (Jump)
open Total.Heap
variable {n : Nat}

def readJump : (s : Statement) → Option (Image (fun b => (jump b).body []) s)
  | .block [.jump (.stop none)] => some ⟨false,rfl⟩
  | .block [.jump (.next none)] => some ⟨true,rfl⟩
  | _ => none

def attempt : (s : Statement) →
    Option (Image (fun (p : Route × Bool) => p.1.modern p.2) s)
  | .attempt (.block []) none (some body) => do
    let next ← readJump body
    return ⟨(.cleanup,next.val),by
      conv => lhs; rw [next.property]
      rfl⟩
  | .attempt (.block [.raise r]) (some body) none => do
    let next ← readJump body
    let why ← constant r
    return ⟨(.handler why.val .e,next.val),by
      conv => lhs; rw [next.property,why.property]
      rfl⟩
  | .attempt (.block [.raise r]) (some (.block [])) (some body) => do
    let next ← readJump body
    let why ← constant r
    return ⟨(.both why.val .e,next.val),by
      conv => lhs; rw [next.property,why.property]
      rfl⟩
  | _ => none

def recover : (s : Completions.Flow.Script) → Option (Image Program.flow s)
  | ⟨[x],.none,.block [.loop (.assign y (.num 0)) (.lessThan z 2) (.increment u)
      (.block [.choose (.variable v) (.block [body]) .blank,.value a])]⟩ => do
    let name ← Comparison.Mutable.checkedName x
    let value ← constant a
    let which ← attempt body
    if h : x = y ∧ x = z ∧ x = u ∧ x = v then
      let ok : Values.Text.Representable (GeneratorMeta.ascii x) := name.property.1 ▸ name.property.2
      return ⟨⟨x,ok,value.val,which.val.1,which.val.2⟩,by
        conv => lhs; rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2,value.property,which.property]
        rfl⟩
    else none
  | _ => none

def decode (strict : Bool) (src : Values.Text) : Option Program := do
  let ts ← Completions.nested src
  let script ← Completions.Flow.read false strict ts
  let parsed ← recover script
  guard (ts.map Runtime.Token.lexeme = parsed.val.spelling)
  return parsed.val

def Shared (strict : Bool) (src : Values.Text) (p : Program) :=
  ∃ ts, Completions.nested src = some ts ∧ ts.map Runtime.Token.lexeme = p.spelling ∧
    Completions.Flow.read false strict ts = some p.flow

theorem decoded {p : Program} {src : Values.Text} (ok : decode strict src = some p) :
    Shared strict src p := by
  unfold decode at ok
  obtain ⟨ts,scanned,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,parsed,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,ok⟩ := GeneratorMeta.unpack ok
  have same : pair.val = p := Option.some.inj ok
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scanned,exactTokens,parsed.trans (congrArg some tree)⟩

theorem Shared.names {p : Program} {src : Values.Text} (read : Shared strict src p) :
    Completions.Flow.variableName p.name = true := by
  obtain ⟨_,_,_,parsed⟩ := read
  exact List.all_eq_true.mp (Completions.Flow.parsed parsed).2.2.2.2 p.name (.head _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
