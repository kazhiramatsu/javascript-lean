import Test262FunctionEvalWithParamContext

/-! HasBinding, @@unscopables and GetBindingValue see the same callable identity through different references. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def owner : ObjectPlan → Record
  | .empty | .masked true => .frame 2
  | .shadow | .masked false => .object withId true

theorem located (p : ObjectPlan) :
    resolve env (heap p) chain = some (.normal (some (owner p)),heap p) := by
  cases p with
  | empty | shadow => rfl
  | masked b => cases b <;> rfl

theorem resolves (p : ObjectPlan) :
    Resolves env (heap p) chain (.normal (some (owner p)),heap p) :=
  Compound.Env.resolve_iff.mp (located p)

theorem fetched (p : ObjectPlan) :
    read env (heap p) (some (owner p)) =
      some (.normal (owner p,.object fn),heap p) := by
  cases p with
  | empty | shadow => rfl
  | masked b => cases b <;> rfl

def receiver : Record → Receiver
  | .object i true => .explicit i
  | _ => .absent

def actual (b : Body) :=
  bindThis globalId b.strict (receiver (owner b.obj))

theorem strict_missing (test) : actual ⟨true,.empty,test⟩ = .undef := rfl
theorem sloppy_missing (test) : actual ⟨false,.empty,test⟩ = .object globalId := rfl
theorem strict_hidden (test) : actual ⟨true,.masked true,test⟩ = .undef := rfl
theorem visible (strict test) : actual ⟨strict,.masked false,test⟩ = .object withId := rfl

end JsProof.Test262.FunctionEvalWithParam
