import Test262ClassSuperDispatch

/-!
SuperProperty in a derived constructor, before and after this binding.
A computed key that would bind this is not run if GetThisBinding fails.
Successful construction requires a real SuperCall, the counter update,
property lookup on the home object's parent and a bound completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)
open SuperErrors (child)
open CompoundEnv (referenceError)

def asIndex : Expression State := fun h => do
  let (id,t) ← Delete.construct Delete.objectLayout child.1 h
  return (.normal (.object id),t)

def beforeBinding :=
  SuperRef.evaluate plain child.1.prototype Delete.current asIndex child.2

theorem computed_key :
    ∃ id t, asIndex child.2 = some (.normal (.object id),t) ∧
      SuperCall.Evaluates (Delete.operations Delete.objectLayout child.1.ctor)
        child.1.ctor child.2 (.normal id,t) ∧ Delete.current t = some (.normal (.object id),t) := by
  let id := child.2.nodes.length
  let t := put (child.2.allocate {prototype := some child.1.prototype}).2 Delete.thisName (.object id)
  have ran : Delete.construct Delete.objectLayout child.1 child.2 = some (id,t) := rfl
  exact ⟨id,t,repack ran rfl,(Delete.constructed ran).1,(Delete.constructed ran).2.1⟩

theorem skipped :
    beforeBinding = some (.throwValue (referenceError child.2).1,(referenceError child.2).2) :=
  SuperRef.uninitialized_get (receiver := Delete.current) (home := child.1.prototype)
    (ops := plain) (index := asIndex) (h := child.2) (Delete.uninitialized rfl)

def early (expected : SuperErrors.Expected) : Option World := do
  let (out,h) ← beforeBinding
  let (err,t) ← match out with
    | .normal _ => SuperErrors.fresh h SuperErrors.testCtor
    | _ => SuperErrors.catchError h out
  guard (expected.agrees t err none)
  return t

def Early (expected : SuperErrors.Expected) (t : World) :=
  beforeBinding = some (.throwValue (referenceError child.2).1,t) ∧
    ObjectBox.lookup t Delete.thisName = none ∧
    expected.agrees t (referenceError child.2).1 none = true

theorem early_iff {expected : SuperErrors.Expected} {t : World} :
    early expected = some t ↔ Early expected t := by
  rw [early,skipped,Early,skipped]
  change (do
    guard (expected.agrees (referenceError child.2).2 (referenceError child.2).1 none)
    pure (referenceError child.2).2) = some t ↔ _
  constructor
  · intro ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨rfl,rfl,guarded seen⟩
  · rintro ⟨eq,_,seen⟩
    cases eq
    rw [seen];rfl

def Constructor.startHeap (b : Constructor) := put Delete.initial "calls" (num b.start)

def Constructor.setup (d : Constructor) : Option (Layout × Layout × World) := do
  let (base,h) ← ClassDefault.newClass d.startHeap "B" 0 none
  let t ← ClassDefault.putField h base.prototype "x" (num d.field)
  let (cls,w) ← ClassDefault.newClass t "C" 0 (some base)
  return (base,cls,w)

theorem setup_write {d : Constructor} {base cls : Layout} {w : World}
    (ok : d.setup = some (base,cls,w)) :
    ∃ h t, ClassDefault.newClass d.startHeap "B" 0 none = some (base,h) ∧
      Objects.Set plain.calls h base.prototype (key "x") (num d.field) (.object base.prototype)
        h.nodes.length (.normal true,t) ∧
      ClassDefault.newClass t "C" 0 (some base) = some (cls,w) := by
  obtain ⟨⟨_,_⟩,start,ok⟩ := unpack ok
  obtain ⟨_,written,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,cls,done⟩ := unpack ok
  cases done
  exact ⟨_,_,start,ClassDefault.field_iff.mp written,cls⟩

def Constructor.after (d : Constructor) : Option World := do
  let (base,cls,h) ← d.setup
  let (self,u) ← Delete.construct base cls h
  let w ← ClassDefault.increment u "calls"
  guard (decide (ObjectBox.lookup w Delete.thisName = some (.object self)))
  let (.normal v,t) ← SuperRef.evaluate plain cls.prototype Delete.current getterName.index w | none
  guard (decide (v = num d.seen))
  let (.normal obj,t) ← SuperErrors.finishDerived t | none
  guard (decide (obj = .object self))
  guard (decide (ObjectBox.lookup t "calls" = some (num d.count)))
  return t

def After (d : Constructor) (t : World) : Prop :=
  ∃ base cls h self u w z, d.setup = some (base,cls,h) ∧
    Delete.construct base cls h = some (self,u) ∧
    ClassDefault.increment u "calls" = some w ∧
    ObjectBox.lookup w Delete.thisName = some (.object self) ∧
    SuperRef.evaluate plain cls.prototype Delete.current getterName.index w = some (.normal (num d.seen),z) ∧
    SuperErrors.finishDerived z = some (.normal (.object self),t) ∧
    ObjectBox.lookup t "calls" = some (num d.count)

theorem after_iff {d : Constructor} {t : World} : d.after = some t ↔ After d t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_,_⟩,setup,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,increment,ok⟩ := unpack ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨⟨r,_⟩,get,ok⟩ := unpack ok
    cases r <;> try cases ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨⟨r,_⟩,finish,ok⟩ := unpack ok
    cases r <;> try cases ok
    obtain ⟨_,obj,ok⟩ := unpack ok
    obtain ⟨_,count,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded seen)] at get
    rw [of_decide_eq_true (guarded obj)] at finish
    exact ⟨_,_,_,_,_,_,_,setup,made,increment,of_decide_eq_true (guarded bound),
      get,finish,of_decide_eq_true (guarded count)⟩
  · rintro ⟨_,_,_,_,_,_,_,setup,made,increment,bound,get,finish,count⟩
    unfold Constructor.after
    refine repack setup (repack made (repack increment ?_))
    refine repack (by rw [decide_eq_true bound];rfl) (repack get ?_)
    refine repack (by rw [decide_eq_true (Eq.refl _)];rfl) (repack finish ?_)
    refine repack (by rw [decide_eq_true (Eq.refl _)];rfl) ?_
    exact repack (by rw [decide_eq_true count];rfl) rfl
end JsProof.Test262.ClassSuper
