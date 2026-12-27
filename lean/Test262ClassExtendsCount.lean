import Test262ClassExtendsReject

/-!
A configurable getter can return null on the first attempt and an
invalid parent on the second. The heap left by its one invocation is
retained even when the returned value causes the class definition to fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ObjectBox (Brand)

def bound := Callable.bound .ordinary

def installGetter (h : World) (id : ObjectId) : Option (ObjectId × World) := do
  let (.object fn,t) := ObjectBox.generated h .undef | none
  return (fn,← accessor t id fn false true)

def ownGetter (id fn : ObjectId) : Found :=
  ⟨id,.accessor (some fn) none false true⟩

def countCall (v : V) : Objects.Calls State := fun _ _ _ h =>
  match ClassDefault.increment h "calls" with
  | some t => (.normal v,t)
  | none => (.throwValue .undef,h)

def countOps (id : ObjectId) (v : V) :=
  bound.ops id Brand.function.prototype (ordinaryGet (countCall v))

def count (h : World) (id : ObjectId) (v : V) : Option (Outcome State Parent) := do
  let (fn,t) ← installGetter h id
  guard (decide (search t id (key "prototype") t.nodes.length = some (some (ownGetter id fn))))
  let _ ← ClassDefault.increment t "calls"
  ClassDefinition.select (countOps id v) t (.object id)

def Counted (h : World) (id : ObjectId) (v : V) (out : Objects.Completion Parent) (t : World) :=
  ∃ fn w, installGetter h id = some (fn,w) ∧
    Search w id (key "prototype") w.nodes.length (some (ownGetter id fn)) ∧
    ClassDefault.increment w "calls" = some t ∧
    Get (countCall v) w id (key "prototype") (.object id) w.nodes.length (.normal v,t) ∧
    ClassDefinition.Selected (countOps id v) w (.object id) (out,t) ∧
    ClassDefinition.checked id v = out

variable {id fn : ObjectId} {h w t : World} {v : V} {out : Objects.Completion Parent}

theorem counted_once (found : Search w id (key "prototype") w.nodes.length (some (ownGetter id fn)))
    (inc : ClassDefault.increment w "calls" = some t) :
    Get (countCall v) w id (key "prototype") (.object id) w.nodes.length (.normal v,t) ∧
    ClassDefinition.select (countOps id v) w (.object id) =
      some (ClassDefinition.checked id v,t) := by
  have call : countCall v fn (.object id) [] w = (.normal v,t) := by rw [countCall,inc]
  have read : Get (countCall v) w id (key "prototype") (.object id) w.nodes.length
      (.normal v,t) := by
    refine ⟨_,found,?_⟩
    rw [← call]
    exact .getter
  exact ⟨read,ClassDefinition.through_get ((ClassDefinition.gate_exact _ _ _).mpr
    (Constructible.bound .ordinary)) (Objects.get_iff.mp read)⟩

theorem count_iff : count h id v = some (out,t) ↔ Counted h id v out t := by
  constructor
  · intro ok
    obtain ⟨⟨fn,w⟩,install,ok⟩ := unpack ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    obtain ⟨u,inc,ok⟩ := unpack ok
    have found := search_iff.mpr (of_decide_eq_true (guarded hit))
    obtain ⟨read,run⟩ := counted_once (v := v) found inc
    have eq := Option.some.inj (run.symm.trans ok)
    cases eq
    exact ⟨fn,w,install,found,inc,read,ClassDefinition.select_iff.mp run,rfl⟩
  · rintro ⟨_,_,install,found,inc,_,selected,_⟩
    unfold count
    refine repack install (repack (by rw [decide_eq_true (search_iff.mp found)];rfl) ?_)
    exact repack inc (ClassDefinition.select_iff.mpr selected)

def Getter.startHeap (p : Getter) := put SuperErrors.initial "calls" (num p.start)

def Getter.run (p : Getter) : Option World := do
  let (_,id,h) ← boundPlain p.startHeap
  let (.normal parent,t) ← count h id p.first | none
  let (_,w) ← ClassBuild.build t "C" parent
  guard (decide (ObjectBox.lookup w "calls" = some (num p.want)))
  let (out,t) ← count (put w "calls" (num p.reset)) id p.second
  guard (p.expected.accepts out)
  guard (decide (ObjectBox.lookup t "calls" = some (num p.after)))
  return t

def Getter.Passed (p : Getter) (z : World) :=
  ∃ origin id h parent t cls w,
    boundPlain p.startHeap = some (origin,id,h) ∧
    Counted h id p.first (.normal parent) t ∧ ClassBuild.build t "C" parent = some (cls,w) ∧
    ObjectBox.lookup w "calls" = some (num p.want) ∧
    Counted (put w "calls" (num p.reset)) id p.second .typeError z ∧
    p.expected = .type ∧ ObjectBox.lookup z "calls" = some (num p.after)

theorem getter_iff {p : Getter} {z : World} : p.run = some z ↔ p.Passed z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_,_⟩,initial,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,first,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨⟨_,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,want,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,second,ok⟩ := unpack ok
    obtain ⟨_,caught,ok⟩ := unpack ok
    obtain ⟨_,after,done⟩ := unpack ok
    cases done
    obtain ⟨e,rfl⟩ := catches_iff.mp (guarded caught)
    exact ⟨_,_,_,_,_,_,_,initial,count_iff.mp first,built,of_decide_eq_true (guarded want),
      count_iff.mp second,e,of_decide_eq_true (guarded after)⟩
  · rintro ⟨_,_,_,_,_,_,_,initial,first,built,want,second,e,after⟩
    unfold Getter.run
    refine repack initial (repack (count_iff.mpr first) (repack built ?_))
    refine repack (by rw [decide_eq_true want];rfl) (repack (count_iff.mpr second) ?_)
    exact repack (by rw [e];rfl) (repack (by rw [decide_eq_true after];rfl) rfl)
end JsProof.Test262.ClassExtends
