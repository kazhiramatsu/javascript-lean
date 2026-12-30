import Test262SmTargetDefaultsSlices
import Test262CallTargetFrame
import Test262EvalResultTransfer

/-!
Fresh ordinary function pairs, preserving the realm's Function.prototype.toString identity and prior functions across all subsequent calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (ascii unpack guarded repack V key flag num str fn hidden)
open FunctionNew (Store deny ordinary ordinaryFunction ordinaryPrototype)
open CallTarget (Frame getNewTarget)

def parent := fn 0 "" 0 [hidden "constructor" (.object 3) true,hidden "toString" (.object 4) true]
def display := fn 1 "toString" 0
def initial := ((FunctionNew.start.setNode 1 parent).allocate display).2

def Ready (h : Store) := h.node 1 = some parent ∧ h.node 4 = some display

theorem ready : Ready initial := ⟨rfl,rfl⟩

def Extends (h t : Store) := ∀ j o, h.node j = some o → t.node j = some o

variable {h t u : Store}

theorem Extends.trans (a : Extends h t) (b : Extends t u) : Extends h u :=
  fun i o ok => b i o (a i o ok)

theorem extends_alloc (o : Object) (h : Store) : Extends h (h.allocate o).2 :=
  fun _ _ ok => Heap.allocate_preserves ok _

theorem Ready.kept (ok : Ready h) (step : Extends h t) : Ready t :=
  ⟨step _ _ ok.1,step _ _ ok.2⟩

structure Active (h : Store) (name : String) (arity proto f : Nat) : Prop where
  function : h.node f = some (ordinaryFunction name arity proto)
  back : h.node proto = some (ordinaryPrototype f)

structure Made (h : Store) (name : String) (n proto f : Nat) (t : Store) : Prop where
  allocation : ordinary h name n = (f,t)
  prototype : proto = h.nodes.length
  slot : f = proto+1
  unused : h.node f = none
  binding : Active t name n proto f
  extendsBefore : Extends h t

theorem made (h : Store) (name : String) (n : Nat) :
    Made h name n h.nodes.length (ordinary h name n).1 (ordinary h name n).2 := by
  obtain ⟨id,_,fresh,proto,call,kept,_⟩ := FunctionNew.pair h name n
  exact ⟨rfl,rfl,id,fresh,⟨call,proto⟩,kept⟩

variable {name : String} {arity proto f : Nat}

theorem Active.kept (ok : Active h name arity proto f) (step : Extends h t) :
    Active t name arity proto f := ⟨step _ _ ok.function,step _ _ ok.back⟩

theorem Active.prototype (ok : Active h name arity proto f) :
    Get deny h f (key "prototype") (.object f) 1 (.normal (.object proto),h) :=
  ⟨_,.own ok.function rfl,.data⟩

theorem Active.toString (ok : Active h name arity proto f) (base : Ready h) :
    Get deny h f (key "toString") (.object f) 2 (.normal (.object 4),h) :=
  ⟨_,.parent ok.function rfl rfl (.own base.1 rfl),.data⟩

theorem Made.distinct (ok : Made h name arity proto f t)
    (present : h.node j = some o) : f ≠ j := by
  intro eq
  rw [←eq,ok.unused] at present
  cases present

end JsProof.Test262.SmTargetDefaults
