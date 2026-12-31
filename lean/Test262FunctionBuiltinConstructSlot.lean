import Test262FunctionBuiltinConstructSkip

/-! A shared, read-only projection of the realm. The callable bit is
independent of the visible name and data/accessor distinction. Each
callable has to be identified by its own path in the catalogue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

structure Realm where
  node : Bool
  heap : Store
  call : Calls Unit
  owner : Owner → ObjectId
  callable : ObjectId → Bool

def Realm.function (r : Realm) : V → Bool
  | .object i => r.callable i
  | _ => false

inductive Slot (r : Realm) (base : ObjectId) : Descriptor → V → Prop where
  | data : Slot r base (.data v w e c) v
  | absent : Slot r base (.accessor none s e c) .undef
  | getter : r.call g (.object base) [] r.heap = (.normal v,r.heap) →
      Slot r base (.accessor (some g) s e c) v

theorem read_slot (visible : Slot r i d v) :
    Read r.call r.heap (.object i) (some d) (.normal v,r.heap) := by
  cases visible with
  | data => exact .data
  | absent => exact .missing
  | getter result => rw [← result]; exact .getter

def Classified (r : Realm) (owner : Owner) (x : Text) (v : V) :=
  r.function v = true ↔
    ∃ k m, x = ascii k ∧ Known r.node (owner.path k) m

def Loaded (r : Realm) (owner : Owner) (o : Object) (x : Text) :=
  ∃ d v, o.own (.string x) = some d ∧ Slot r (r.owner owner) d v ∧ Classified r owner x v

def ReadAndTested (r : Realm) (owner : Owner) (x : Text) :=
  ∃ v, Get r.call r.heap (r.owner owner) (.string x) (.object (r.owner owner)) 1
    (.normal v,r.heap) ∧
    (r.function v = true → ∃ k m, x = ascii k ∧ Raises r.node (owner.path k) m)

theorem read_tested {r : Realm} (base : r.heap.node (r.owner owner) = some o)
    (entry : Loaded r owner o x) : ReadAndTested r owner x := by
  obtain ⟨d,v,prop,seen,recognized⟩ := entry
  refine ⟨v,⟨_,.own base prop,read_slot seen⟩,?_⟩
  intro fn
  obtain ⟨k,m,label,known⟩ := recognized.mp fn
  exact ⟨k,m,label,raises known⟩

end JsProof.Test262.FunctionBuiltinConstruct
