import Test262FunctionStrictCallerEvents

/-! The two target declarations are instantiated before evaluation. Their unused bodies cannot affect the inherited access. Wrapper and call-frame allocations are projected away. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStrictCaller
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open ThrowType (Accessors Store Invocation invoke pair proto initial functionObject standard splitLayout
  thrower callable addRestricted installed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def scripts (layout : Accessors) : Store :=
  (((initial layout).allocate functionObject).2.allocate functionObject).2

def bar := 8
def baz := 9

def freshState (layout : Accessors) (trace : List Invocation) : Store :=
  {scripts layout with extra := trace}

theorem related {i} (slot : i = bar ∨ i = baz) (layout k trace) :
    Linked layout (freshState layout trace) i k := by
  constructor
  · refine ⟨functionObject,?_,rfl,rfl⟩
    rcases slot with rfl | rfl <;> rfl
  · exact ⟨addRestricted {prototype := some ThrowType.parent} layout,rfl,installed ..⟩

def initialState (layout) := freshState layout []
def finalState (layout) (a b : Probe) :=
  b.after layout baz (a.after layout bar (initialState layout))

def pairOf (layout) (a b : Probe) :=
  Restricted bar (initialState layout) a.field a.write (a.after layout bar (initialState layout)) ∧
  Restricted baz (a.after layout bar (initialState layout)) b.field b.write (finalState layout a b)

theorem sequence {layout} (live : Active layout) (a b : Probe) : pairOf layout a b :=
  ⟨access live a (related (.inl rfl) _ _ _),
    access live b (related (.inr rfl) _ _ [⟨a.selected layout,.object bar,a.args⟩])⟩

theorem trace (layout) (a b : Probe) :
    let t := finalState layout a b
    t.nodes = (initialState layout).nodes ∧ t.extra = [
      ⟨b.selected layout,.object baz,b.args⟩,⟨a.selected layout,.object bar,a.args⟩] := ⟨rfl,rfl⟩

end JsProof.Test262.FunctionStrictCaller
