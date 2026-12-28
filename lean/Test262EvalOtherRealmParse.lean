import Test262EvalOtherRealmRoute

/-!
Read the entire Script, decode the complete embedded statement and bind the same identifier into both assertions. Only side-effect-free integer initializers are supported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalOtherRealm
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects.Compound
open EvalCells (Store root top readValue read_iff_value context absent absent_iff)
open EvalVisibility (Body Recovered inner recovered)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)

def lex := AsyncFromSync.lexAll

structure Program where
  source : Text
  name : String
  literal : Nat
  callerType : Text
  property : Nat
  deriving Lean.ToExpr

namespace Read

def binding (s : Text) : Option (String × Nat) := do
  let ⟨false,name,.binding n⟩ ← inner s | none
  pure (name,n)

theorem binding_iff {s x n} : binding s = some (x,n) ↔
    inner s = some (programBody x n) := by
  constructor
  · intro ok
    obtain ⟨⟨d,y,c⟩,found,ok⟩ := unpack ok
    cases d <;> cases c <;> cases ok
    exact found
  · intro ok
    exact repack ok rfl

def script : Reader Program := fun ts => do
  let t ← take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "var",.word "otherEval",.eq,.word "other",.dot,.word "eval",
    .semi,.word "otherEval",.lp] ts
  let (arg,t) ← textToken t
  let (x,n) ← binding arg
  let t ← take [.rp,.semi] t
  let (ty,t) ← EvalVisibility.Read.expectString [.word "typeof",.word x] t
  let (got,t) ← EvalVisibility.Read.expect [.word "other",.dot,.word x] false t
  pure (⟨arg,x,n,ty,got⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

theorem argument {ts p} (ok : parse ts = some p) :
    Recovered p.source (programBody p.name p.literal) := by
  have parsed := parse_iff.mp ok
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨arg,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨⟨x,n⟩,body,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  rw [← (Prod.mk.inj (Option.some.inj parsed)).1]
  exact recovered (Read.binding_iff.mp body)

end JsProof.Test262.EvalOtherRealm
