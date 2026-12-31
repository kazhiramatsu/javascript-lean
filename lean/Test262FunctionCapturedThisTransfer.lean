import Test262FunctionCapturedThisLookup

/-! The call to h or g is resolved in the declaration environment. Returning the closure first changes its call reference to a bare value. The captured lexical records used for the inner identifier stay the same. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

def helper (s : Site) : Context Unit :=
  {FunctionEvalWithParam.env with
    name := ascii (label s)
    load := fun _ i => if i = 1 then some (.object (capture s).1) else none }

def Bound (s : Site) (outside : List Record) :=
  Resolves (helper s) (mem s) (captured s outside) (.normal (some (.frame 1)),mem s) ∧
    read (helper s) (mem s) (some (.frame 1)) =
      some (.normal (.frame 1,.object (capture s).1),mem s)

theorem recognized (s : Site) (outside) : Bound s outside := by
  refine ⟨Compound.Env.resolve_iff.mp ?_,rfl⟩
  cases s <;> rfl

inductive Transfer (s : Site) (outside : List Record) : Bool → Receiver → Prop where
  | immediate : Bound s outside → Transfer s outside false (receiver (.frame 1))
  | returned : Bound s outside → Transfer s outside true .absent

theorem transfer (s : Site) (outside) (escape) : Transfer s outside escape .absent := by
  cases escape
  · exact .immediate (recognized ..)
  · exact .returned (recognized ..)

inductive Called (strict : Bool) (s : Site) (outside : List Record) (escape : Bool) :
    V → Prop where
  | dispatch :
    FunctionAnonymousBinding.Fresh (setup s) (label s) (capture s).1 (mem s) →
    Transfer s outside escape self →
    Resolves (ctx s) (mem s) (start s outside) (.normal (some r),t) →
    read (ctx s) t (some r) = some (.normal (r,.object target.1),u) →
    u.node target.1 = some (FunctionNew.ordinaryFunction "strictThis" 0 base.nodes.length) →
    Called strict s outside escape (bindThis globalId strict (receiver r))

theorem called (strict s outside escape) : Called strict s outside escape (result strict s) :=
  .dispatch (fresh _) (transfer ..) (Compound.Env.resolve_iff.mp (located ..))
    (fetched _) (target_survives _)

theorem forced {strict s outside escape v}
    (call : Called strict s outside escape v) : v = result strict s := by
  cases call with
  | dispatch _ _ resolved _ _ =>
    have eq := Option.some.inj ((Compound.Env.resolve_iff.mpr resolved).symm.trans (located s outside))
    injection eq with found _
    cases found
    rfl

end JsProof.Test262.FunctionCapturedThis
