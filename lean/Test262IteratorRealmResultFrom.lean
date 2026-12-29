import Test262IteratorRealmError
import Test262IteratorEager

/-! A method from another realm shares @@iterator but uses its own
%Iterator.prototype% in OrdinaryHasInstance. In the negative case
the wrapper must have the method realm's wrapper prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRealmResult
open Objects Values
open IteratorRealms
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory data)
open IteratorInputs (context)
open IteratorPlan (staticRead static_get)
open Iteration.From (Handle Config Obtained Exposed obtainRecord expose)

def items (xs : List Nat) := xs.map (fun n => Datum.number (.ofNat n))

def cfg (r : Side) : Config :=
  ⟨Symbols.Constant.iterator.id,r.atId IteratorFrom.stringProto,
    r.prototype,r.atId IteratorFrom.wrapProto⟩

theorem common_symbol (r s : Side) : (cfg r).symbol = (cfg s).symbol := rfl

theorem main_cfg : cfg .main = IteratorFrom.cfg := rfl

def convert (h : Memory) (i : ObjectId) (r : Side) : Option (Handle × Memory) := do
  guard (globalRead h r "Iterator" r.iterator)
  guard (decide (staticRead h r.iterator (key "from") = some (.object (r.atId IteratorShape.fromId))))
  let (.normal record,t) ← obtainRecord context.hooks (cfg r) h (.object i) | none
  guard (!(data t).invalid)
  guard (decide (staticRead t r.iterator (key "prototype") = some (.object r.prototype)))
  let (.normal w,z) ← expose (cfg r) t record | none
  return (w,z)

def Layout (r : Side) (h : Memory) (a : Iteration.Record) (w : Handle) (t : Memory) :=
  (Reach h a.iterator r.prototype ∧ w.id = a.iterator ∧ w.slot = none ∧ t = h) ∨
  (¬ Reach h a.iterator r.prototype) ∧ h.node w.id = none ∧
    t.node w.id = some {prototype := some (r.atId IteratorFrom.wrapProto)} ∧ w.slot = some a

def ObtainedFrom (h : Memory) (i : ObjectId) (r : Side) (w : Handle) (z : Memory) :=
  GlobalRead h r "Iterator" r.iterator ∧
  Get context.hooks.call h r.iterator (key "from") (.object r.iterator) h.nodes.length
    (.normal (.object (r.atId IteratorShape.fromId)),h) ∧
  ∃ record t, Obtained context.hooks (cfg r) h (.object i) (.normal record,t) ∧
    (data t).invalid = false ∧
    Get context.hooks.call t r.iterator (key "prototype") (.object r.iterator) t.nodes.length
      (.normal (.object r.prototype),t) ∧
    Exposed (cfg r) t record (.normal w,z) ∧ Layout r t record w z

theorem obtained {h i r w z} (ok : convert h i r = some (w,z)) : ObtainedFrom h i r w z := by
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal a =>
    obtain ⟨_,clean,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨status,u⟩,made,eq⟩ := Assign.bind_some_iff.mp rest
    cases status with
    | normal handle =>
      cases eq
      have shown := Iteration.From.exposed_iff.mp made
      exact ⟨global_read (guarded found),static_get (of_decide_eq_true (guarded method)) _,
        a,t,Iteration.From.obtained_iff.mp ran,IteratorTrace.false_of_guard clean,
        static_get (of_decide_eq_true (guarded proto)) _,shown,Iteration.From.preserves shown⟩
    | _ => cases eq
  | _ => cases rest

end JsProof.Test262.IteratorRealmResult
