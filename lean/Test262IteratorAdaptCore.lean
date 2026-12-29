import Test262IteratorFromDispatch
import Test262IteratorEager

/-! Identity, wrapper allocation and rejected inputs all use the same
Iterator.from path. Callers can supply an explicit method table or
ordinary hooks for a later mutation trace. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorAdapt
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell data)
open IteratorPlan (iterProto iterCtor staticRead static_get)
open IteratorShape (fromId)
open IteratorFrom (cfg)
open Iteration.From (Handle)
open Assignment.Closing (Hooks)

def convert (ops : Hooks Cell) (h : Memory) (v : V) :
    Option (Outcome Cell Handle) := do
  guard (decide (staticRead h iterCtor (key "from") = some (.object fromId)))
  guard (decide (staticRead h iterCtor (key "prototype") = some (.object iterProto)))
  let out ← Iteration.From.run ops cfg h v
  guard (!(data out.2).invalid)
  return out

def Converted (ops : Hooks Cell) (h : Memory) (v : V) (out : Outcome Cell Handle) :=
  Get ops.call h iterCtor (key "from") (.object iterCtor) h.nodes.length
    (.normal (.object fromId),h) ∧
  Get ops.call h iterCtor (key "prototype") (.object iterCtor) h.nodes.length
    (.normal (.object iterProto),h) ∧
  Iteration.From.Returned ops cfg h v out ∧ (data out.2).invalid = false

theorem converted {ops h v out} (ok : convert ops h v = some out) : Converted ops h v out := by
  obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨static_get (of_decide_eq_true (guarded one)) _,
    static_get (of_decide_eq_true (guarded two)) _,Iteration.From.run_iff.mp ran,
    IteratorTrace.false_of_guard valid⟩

theorem agrees (e : IteratorFrom.Env) (h : Memory) (v : V) :
    convert (IteratorFrom.hooks e) h v = IteratorFrom.convert e iterCtor h v := rfl

inductive Test where
  | iterable | instanceOf
  deriving Repr, Lean.ToExpr

def inspect (h : Memory) (i : ObjectId) : Test → Option Bool
  | .iterable => (search h i IteratorStream.iteratorKey h.nodes.length).map Option.isSome
  | .instanceOf => Lineage.contains h i iterProto

def Inspected (h : Memory) (i : ObjectId) (b : Bool) : Test → Prop
  | .iterable => ∃ found, Search h i IteratorStream.iteratorKey h.nodes.length found ∧
      found.isSome = b
  | .instanceOf => b = true ↔ Reach h i iterProto

theorem inspected {h i q b} (ok : inspect h i q = some b) : Inspected h i b q := by
  cases q with
  | iterable =>
    obtain ⟨found,hit,rfl⟩ := Assign.map_some ok
    exact ⟨found,search_iff.mpr hit,rfl⟩
  | instanceOf => exact Lineage.contains_iff ok

end JsProof.Test262.IteratorAdapt
