import JPreservationBridgeMutableSyntax

/-!
The two readings of the source have different information. Check all
Flow variable names and mutations, then require the exact token stream
including the initial var or its absence. An unsupported case yields none.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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

def checkedName (name : String) :
    Option {k : String // k = name ∧ Values.Text.Representable (GeneratorMeta.ascii k)} :=
  let bytes := GeneratorMeta.ascii name
  if h : bytes.all (fun n => n < 65536) = true ∧ bytes.length ≤ 9007199254740991 then
    some ⟨name,rfl,fun n mem => of_decide_eq_true (List.all_eq_true.mp h.1 n mem),h.2⟩
  else none

def checkedUpdate (x : String) : (b : Bool) → (u : Completions.Flow.Mutation) →
    Option (Image (fun _ : Unit => if b then Completions.Flow.Mutation.assign x (.bool false)
      else .none) u)
  | true,.assign y (.bool false) =>
    if h : x = y then some ⟨(),by rw [h]; rfl⟩ else none
  | false,.none => some ⟨(),rfl⟩
  | _,_ => none

def recover (inside : Bool) : (s : Completions.Flow.Script) → Option (Image Counter.flow s)
  | ⟨[x],.none,.block [.value v,.loop (.assign y (.bool b)) (.variable z) u body]⟩ => do
    let name ← checkedName x
    let value ← constant v
    let update ← checkedUpdate x b u
    let arm ← segment body
    if h : x = y ∧ x = z ∧ arm.val.mark.mode ≠ .stop then
      let ok : Values.Text.Representable (GeneratorMeta.ascii x) := name.property.1 ▸ name.property.2
      return ⟨⟨x,ok,inside,b,value.val,arm.val,h.2.2⟩,by
        conv => lhs; rw [← h.1,← h.2.1,value.property,update.property,arm.property]
        rfl⟩
    else none
  | _ => none

def inside : Completions.Tokens → Bool
  | ⟨.word "var",_⟩ :: _ => false
  | _ => true

def decode (strict : Bool) (src : Values.Text) : Option Counter := do
  let ts ← Completions.nested src
  let script ← Completions.Flow.read false strict ts
  let parsed ← recover (inside ts) script
  guard (ts.map Runtime.Token.lexeme = parsed.val.spelling)
  return parsed.val

def Shared (strict : Bool) (src : Values.Text) (p : Counter) :=
  ∃ ts, Completions.nested src = some ts ∧ ts.map Runtime.Token.lexeme = p.spelling ∧
    Completions.Flow.read false strict ts = some p.flow

theorem decoded {p : Counter} {src : Values.Text} (ok : decode strict src = some p) :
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

theorem Shared.names {p : Counter} {src : Values.Text} (read : Shared strict src p) :
    Completions.Flow.variableName p.name = true := by
  obtain ⟨_,_,_,parsed⟩ := read
  exact List.all_eq_true.mp (Completions.Flow.parsed parsed).2.2.2.2 p.name (.head _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
