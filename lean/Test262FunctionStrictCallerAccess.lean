import Test262ThrowTypeHeap
import Test262FunctionProxyMetadata

/-! ECMA-262 §§10.2.4, 10.2.4.1. Require a fresh strict function with no
own restricted property. Its prototype supplies the accessor, while
the accessor call receives the strict function. -/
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

abbrev Field := ThrowType.Name

structure Linked (layout : Accessors) (h : Store) (i : ObjectId) (k : Field) : Prop where
  path : ∃ obj, h.node i = some obj ∧ obj.own k.key = none ∧ obj.prototype = some proto
  descriptor : ∃ obj, h.node proto = some obj ∧ obj.own k.key = some (pair layout k)

variable {layout : Accessors} {h : Store} {i : ObjectId} {k : Field}

theorem lookup (edge : Linked layout h i k) (n : Nat) :
    Search h i k.key (n+2) (some ⟨proto,pair layout k⟩) := by
  obtain ⟨_,function,absent,parent⟩ := edge.path
  obtain ⟨_,found,own⟩ := edge.descriptor
  exact .parent function absent parent (.own found own)

def touched (h : Store) (id i : ObjectId) (args : List V) : Store :=
  {h with extra := (⟨id,.object i,args⟩ : Invocation) :: h.extra}

theorem getter (edge : Linked layout h i k)
    (call : callable (layout k .getter) = true) (n : Nat) :
    Get invoke h i k.key (.object i) (n+2) (.typeError,touched h (layout k .getter) i []) := by
  refine ⟨_,lookup edge n,?_⟩
  have run : invoke (layout k .getter) (.object i) [] h =
      (.typeError,touched h (layout k .getter) i []) := by
    rw [invoke,ite_eq_left call]
    rfl
  rw [← run]
  exact .getter

theorem setter (edge : Linked layout h i k)
    (call : callable (layout k .setter) = true) (n : Nat) (v : V) :
    Objects.Set invoke h i k.key v (.object i) (n+2)
      (.typeError,touched h (layout k .setter) i [v]) := by
  refine ⟨_,lookup edge n,?_⟩
  have run : Outcome.map (fun _ => true) (invoke (layout k .setter) (.object i) [v] h) =
      (.typeError,touched h (layout k .setter) i [v]) := by
    rw [invoke,ite_eq_left call]
    rfl
  rw [← run]
  exact .setter

end JsProof.Test262.FunctionStrictCaller
