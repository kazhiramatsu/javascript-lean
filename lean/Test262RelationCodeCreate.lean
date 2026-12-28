import Test262RelationCodeStrings

/-!
Normal function creation allocates a constructor and a distinct prototype in the original realm. Changes to a previously captured prototype's fields and replacement of the constructor's prototype property use separate reference paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationCode
open Values (Text Datum Number)
open RelationOrder (Statement Operator Binary Body Term Atom Store V key units read write)

open Objects

def hoist (h : Store) : Op → Store
  | .base s => RelationOrder.hoist h s
  | _ => h

def prepared (loose : Bool) (f : Factory) :=
  f.rest.foldl hoist (RelationOrder.bind (RelationOrder.initial loose) f.name .undef)

def construct (f : Factory) (h : Store) : Option (ObjectId × Store) := do
  let body ← Inner.compile f.how
  let (id,t) := RelationOrder.closure h body
  pure (id,RelationOrder.bind t f.name (.object id))

def Built (f : Factory) (h : Store) (id : ObjectId) (s : Store) :=
  ∃ body t, Inner.compile f.how = some body ∧ RelationOrder.closure h body = (id,t) ∧
    s = RelationOrder.bind t f.name (.object id)

theorem construct_iff {f h id s} : construct f h = some (id,s) ↔ Built f h id s := by
  constructor
  · intro hit
    obtain ⟨body,compiled,ok⟩ := Assign.bind_some_iff.mp hit
    cases fresh : RelationOrder.closure h body with
    | mk i t =>
      rw [fresh] at ok
      cases ok
      exact ⟨body,t,compiled,fresh,rfl⟩
  · rintro ⟨body,t,compiled,fresh,rfl⟩
    simp only [construct,compiled,Option.bind_eq_bind,Option.bind_some,fresh]
    rfl

def objectAt (f : ObjectId) : Object :=
  {prototype := some 10, properties := [(key "prototype",.data (.object (f+1)) true false false)]}

def protoAt (f : ObjectId) : Object :=
  {prototype := some 9, properties := [(key "constructor",RelationOrder.prop (.object f))]}

theorem Built.fresh {f h id s} (made : Built f h id s) :
    id = h.nodes.length ∧ h.node id = none ∧ s.node id = some (objectAt id) ∧
    s.node (id+1) = some (protoAt id) ∧ RelationOrder.lookup s f.name = some (.object id) := by
  obtain ⟨body,t,_,hit,rfl⟩ := made
  cases hit
  let fn := objectAt h.nodes.length
  let x := (h.allocate fn).2
  let p := protoAt h.nodes.length
  refine ⟨rfl,h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) p,?_,
    RelationOrder.binding ..⟩
  have second := x.node_allocate p
  change (x.allocate p).2.node (h.nodes.length+1) = _
  have next : (x.allocate p).1 = h.nodes.length+1 := by
    change (h.nodes ++ [fn]).length = _
    rw [List.length_append]
    rfl
  rw [← next]
  exact second

def edit (h : Store) (i : ObjectId) : Change → Option Store
  | .set v => write h i (key "prototype") (.primitive v)
  | .inheritObject => write h i (key "prototype") (.object 9)
  | .property field v => do
    let (.normal (.object p),s) ← read h i (key "prototype") | none
    guard (p = i+1)
    write s p (key field) (.primitive v)

def Changed (h : Store) (i : ObjectId) (change : Change) (t : Store) : Prop :=
  match change with
  | .set v =>
    Set RelationOrder.dormant h i (key "prototype") (.primitive v) (.object i) h.nodes.length (.normal true,t)
  | .inheritObject =>
    Set RelationOrder.dormant h i (key "prototype") (.object 9) (.object i) h.nodes.length (.normal true,t)
  | .property field v => ∃ s,
    Get RelationOrder.dormant h i (key "prototype") (.object i) h.nodes.length (.normal (.object (i+1)),s) ∧
    Set RelationOrder.dormant s (i+1) (key field) (.primitive v) (.object (i+1)) s.nodes.length (.normal true,t)

theorem edit_iff {h i c t} : edit h i c = some t ↔ Changed h i c t := by
  cases c with
  | set | inheritObject => exact RelationOrder.write_iff
  | property field v =>
    constructor
    · intro ran
      obtain ⟨⟨r,s⟩,hit,ok⟩ := Assign.bind_some_iff.mp ran
      cases r with
      | normal value =>
        cases value with
        | object p =>
          by_cases eq : p = i+1
          · subst p
            simp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some,pure] at ok
            exact ⟨s,RelationOrder.read_iff.mp hit,RelationOrder.write_iff.mp ok⟩
          · simp only [guard,ite_eq_right eq,Option.bind_eq_bind,Option.bind_none,failure] at ok
            cases ok
        | _ => cases ok
      | _ => cases ok
    · rintro ⟨s,hit,ok⟩
      refine Assign.bind_some_iff.mpr ⟨_,RelationOrder.read_iff.mpr hit,?_⟩
      simp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some,pure]
      exact RelationOrder.write_iff.mpr ok

/-- Replacing the value of F.prototype is an update to F's data property
    alone. In particular it does not set the prototype of any earlier
    instance, and does not remove the old prototype's constructor slot. -/
theorem replacement {h t : Store} {i : ObjectId} {o : Object} {old value : V}
    (node : h.node i = some o)
    (slot : o.own (key "prototype") = some (.data old true false false))
    (set : write h i (key "prototype") value = some t) :
    (∃ current, t.node i = some current ∧
      current.own (key "prototype") = some (.data value true false false)) ∧
    ∀ j, j ≠ i → t.node j = h.node j := by
  let d : Descriptor := .data value true false false
  let updated := o.put (key "prototype") d
  have done : write h i (key "prototype") value = some (h.setNode i updated) := by
    have bound := Heap.node_lt node
    cases n : h.nodes.length with
    | zero => rw [n] at bound; exact False.elim (Nat.not_lt_zero _ bound)
    | succ m =>
      apply RelationOrder.write_iff.mpr
      rw [n]
      exact ⟨some ⟨i,.data old true false false⟩,.own node slot,
        by
          apply write_iff.mpr
          simp only [Option.map_some,writeDescriptor,writeData,node,Object.replacement,slot]
          rfl⟩
  have same := Option.some.inj (set.symm.trans done)
  subst t
  exact ⟨⟨updated,Heap.node_setNode node updated,Object.own_put ..⟩,
    fun j ne => h.node_setNode_other ne updated⟩

end JsProof.Test262.RelationCode
