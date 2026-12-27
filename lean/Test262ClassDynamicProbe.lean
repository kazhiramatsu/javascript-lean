import Test262ClassDynamicConstruct

/-!
Probe own attributes through the same helper semantics as other
generator properties. The prototype inspection counts only enumerable
string keys, then checks the own constructor before any write probe.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def Result.graphOf (r : Result) := graph r.heap

def verified (r : Result) (k : Key) (q : Probe) : Option Graph := do
  let (_,t) ← q.run r.graphOf r.fn k
  return t

def Verified (r : Result) (k : Key) (q : Probe) (t : Graph) :=
  ∃ d, q.run r.graphOf r.fn k = some (d,t) ∧
    GeneratorMeta.Probed r.graphOf r.fn k q d t

def visible : Key × Descriptor → Bool
  | (.string _,d) => d.enumerable
  | _ => false

def inspect (r : Result) (count : Nat) (has : Bool) (q : Probe) : Option Graph := do
  let .object obj ← r.graphOf.data r.fn (key "prototype") | none
  let o ← r.heap.node obj
  guard (decide ((o.properties.filter visible).length = count))
  guard (decide ((o.own (key "constructor")).isSome = has))
  verified r (key "prototype") q

def Inspected (r : Result) (count : Nat) (has : Bool) (q : Probe) (t : Graph) :=
  ∃ obj o, r.graphOf.data r.fn (key "prototype") = some (.object obj) ∧
    Get GeneratorMeta.poisonCall r.graphOf.heap r.fn (key "prototype") (.object r.fn) 12
      (.normal (.object obj),r.graphOf.heap) ∧
    r.heap.node obj = some o ∧ (o.properties.filter visible).length = count ∧
    (o.own (key "constructor")).isSome = has ∧ Verified r (key "prototype") q t

def inherits (r : Result) : Option Graph := do
  let .true ← r.graphOf.instanceTest (.object r.fn) GeneratorMeta.generatorCtor | none
  return r.graphOf

def Inherits (r : Result) (t : Graph) :=
  r.graphOf.instanceTest (.object r.fn) GeneratorMeta.generatorCtor = some true ∧
  ∃ proto, Get GeneratorMeta.poisonCall r.graphOf.heap GeneratorMeta.generatorCtor
      (key "prototype") (.object GeneratorMeta.generatorCtor) 12
      (.normal (.object proto),r.graphOf.heap) ∧
    GeneratorMeta.Chain r.graphOf.heap proto r.fn 12 true ∧ t = r.graphOf

variable {r : Result} {t : Graph} {k : Key} {q : Probe} {count : Nat} {has : Bool}

theorem verified_iff : verified r k q = some t ↔ Verified r k q t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,run,done⟩ := unpack ok
    cases done
    exact ⟨_,run,GeneratorMeta.probed run⟩
  · rintro ⟨_,run,_⟩
    exact repack run rfl

theorem inspect_iff : inspect r count has q = some t ↔ Inspected r count has q t := by
  constructor
  · intro ok
    obtain ⟨v,found,ok⟩ := unpack ok
    cases v with
    | object obj =>
      obtain ⟨_,node,ok⟩ := unpack ok
      obtain ⟨_,visible,ok⟩ := unpack ok
      obtain ⟨_,own,probe⟩ := unpack ok
      exact ⟨_,_,found,GeneratorMeta.data_get found _,node,of_decide_eq_true (guarded visible),
        of_decide_eq_true (guarded own),verified_iff.mp probe⟩
    | _ => cases ok
  · rintro ⟨_,_,found,_,node,count,own,probe⟩
    exact repack found (repack node (repack (x := ()) (by rw [decide_eq_true count];rfl)
      (repack (x := ()) (by rw [decide_eq_true own];rfl) (verified_iff.mpr probe))))

theorem inherits_iff : inherits r = some t ↔ Inherits r t := by
  constructor
  · intro ok
    obtain ⟨b,matched,done⟩ := unpack ok
    cases b <;> cases done
    refine ⟨matched,?_⟩
    have next : (do
      let .object target ← r.graphOf.data GeneratorMeta.generatorCtor (key "prototype") | none
      GeneratorMeta.ancestor r.graphOf.heap target r.fn 12) = some true := by
      unfold GeneratorMeta.World.instanceTest at matched
      dsimp only at matched
      cases shape : r.graphOf.role r.fn <;>
        rw [shape] at matched <;> first | exact matched | cases matched
    obtain ⟨v,found,path⟩ := unpack next
    cases v with
    | object proto =>
      exact ⟨_,GeneratorMeta.data_get found _,GeneratorMeta.ancestor_iff.mp path,rfl⟩
    | _ => cases path
  · rintro ⟨matched,_,_,_,rfl⟩
    exact repack matched rfl
end JsProof.Test262.ClassDynamic
