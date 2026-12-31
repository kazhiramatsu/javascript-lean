import Test262FunctionEvalDeclarationPlan

/-! Project the initialized variable record onto foo. The fresh lexical frame is empty for this lookup. No writes occur in the constructor realm's ambient bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

abbrev Env := Environment V

def bind (v : V) (ambient : Env) : Env :=
  descend .direct (some ⟨v,true,false⟩ :: ambient)

theorem reads (v : V) (ambient : Env) :
    AsyncNamedScope.get (bind v ambient) = some v := rfl

theorem retained (v : V) (ambient : Env) :
    (bind v ambient).drop 2 = ambient := rfl

inductive InvokeInner (ambient : Env) (h : Store) :
    Inner → Bool → Datum → Store → Prop where
  | read :
    AsyncNamedScope.get (bind (.primitive v) ambient) = some (.primitive r) →
    InvokeInner ambient h ⟨false,v⟩ false r h
  | call :
    Fresh h "foo" fn t →
    AsyncNamedScope.get (bind (.object fn) ambient) = some (.object fn) →
    InvokeInner ambient h ⟨true,v⟩ true v t

def innerHeap (h : Store) (q : Inner) :=
  if q.closure then (FunctionNew.ordinary h "foo" 0).2 else h

theorem invoked (ambient h) (q : Inner) :
    InvokeInner ambient h q q.closure q.value (innerHeap h q) := by
  rcases q with ⟨c,x⟩
  cases c
  · exact .read (reads ..)
  · exact .call (fresh ..) (reads ..)

theorem value {ambient h q c v t} (run : InvokeInner ambient h q c v t) :
    c = q.closure ∧ v = q.value := by
  cases run with
  | read same => rw [reads] at same; cases same; exact ⟨rfl,rfl⟩
  | call => exact ⟨rfl,rfl⟩

end JsProof.Test262.FunctionEvalDeclaration
