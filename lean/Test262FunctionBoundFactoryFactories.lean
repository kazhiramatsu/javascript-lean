import Test262FunctionBoundFactoryAccess

/-! The two factory methods run different algorithms. A failed iterator action, an abrupt index definition or a missing terminal step cannot establish either observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def viaFrom (on : Bool) (e : Example) :=
  Iteration.ArrayFrom.run context (fromOps on) 48 (input e.input) .start
def viaOf (on : Bool) (e : Example) :=
  Iteration.ArrayOf.run (ofOps on) fresh receiver (numeric e.input)

def checkFrom (on : Bool) (e : Example) : Bool :=
  match viaFrom on e with
  | some ⟨.complete,.normal (.object i),t⟩ =>
    decide (i = 7 ∧ t.extra.cursor.source = none ∧ t.extra.unsupported = false) && agree t 7 e.expected
  | _ => false

def checkOf (on : Bool) (e : Example) : Bool :=
  match viaOf on e with
  | some ⟨.complete,.normal (.object i),t⟩ => decide (i = 6) && agree t 6 e.expected
  | _ => false

def FromReturns (on : Bool) (e : Example) :=
  ∃ t : Memory, Iteration.ArrayFrom.Runs context (fromOps on) (input e.input) .start
    ⟨.complete,.normal (.object 7),t⟩ ∧
    t.extra.cursor.source = none ∧ t.extra.unsupported = false ∧ Agrees t 7 e.expected

def OfReturns (on : Bool) (e : Example) :=
  ∃ t : Memory, Iteration.ArrayOf.Executes (ofOps on) fresh receiver (numeric e.input)
    ⟨.complete,.normal (.object 6),t⟩ ∧ Agrees t 6 e.expected

end JsProof.Test262.FunctionBoundFactory
