import Test262FunctionMembershipWrapper

/-! Installing an own method through Object.defineProperty is permitted even though Function.prototype's property is non-writable and non-configurable. The optional writable flag precedes value in the descriptor object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def descriptor (writable : Bool) (id : ObjectId) : Object :=
  plainObj ((if writable then [own "writable" (flag true)] else []) ++
    [own "value" (.object id)])

def installed (h : Store) (i : ObjectId) (before : Object) (writable : Bool) (id : ObjectId) :=
  let (_,g) := h.allocate (descriptor writable id)
  g.setNode i (before.put tag (.data (.object id) writable false false))

def Defined (h : Store) (i : ObjectId) (writable : Bool) (id : ObjectId) (t : Store) :=
  let (j,g) := h.allocate (descriptor writable id)
  Properties.defineProperty .object FunctionSurface.hooks g 4 (.object i) tag (.object j) =
    some (Completion.normal (Value.object i),t)

theorem changed {h i writable id t} (ok : Defined h i writable id t) :
    let (j,g) := h.allocate (descriptor writable id)
    ∃ d m before after,
      Properties.toDescriptor FunctionSurface.hooks g 4 (.object j) = some (.normal d,m) ∧
      d.valid = true ∧ m.node i = some before ∧ Properties.Applied before tag d after ∧
      t.node i = some after ∧ t = m.setNode i after :=
  Properties.successful_definition ok

def dataHeap (v : Bool) := (initial.allocate (plainObj [own "foo" (flag v)])).2

def configured (foo : Bool) (writable : Bool := false) :=
  installed (dataHeap foo) localFn (FunctionHeritage.constructorObject 10) writable overrideFn

theorem configurable_own (foo writable) :
    Defined (dataHeap foo) localFn writable overrideFn (configured foo writable) ∧
    Picked (configured foo writable) localFn tag overrideFn := by
  cases writable <;> exact ⟨by rfl',get_iff.mpr rfl⟩

end JsProof.Test262.FunctionMembership
