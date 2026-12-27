import Test262SuperCallsRun

/-!
Resolve a fresh base function and class layout. A successful call must
bind exactly the value returned by Construct. Falling off the end of the
derived body subsequently reads the same binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

structure Entry where
  plan : Plan
  heap : World
  thrown : Option V := none

def derived (h : World) (args : Arguments) (body : Body) (target : Option ObjectId := none) :
    Entry :=
  let fn := h.nodes.length
  let (_,t) := ObjectBox.generated h .undef
  let (child,u) := declare t (some ⟨fn,fn+1⟩)
  {heap := u, plan := {
    child := child, parent := fn, target := target.getD child.ctor, args, body }}

def Entry.run (entry : Entry) : Option (ObjectId × World) :=
  match entry.plan.run entry.heap with
  | (.normal self,w) => some (self,w)
  | _ => none

def Entry.Constructed (e : Entry) (self : ObjectId) (w : World) :=
  e.plan.Executes e.heap (.normal self,w) ∧ Delete.current w = some (.normal (.object self),w) ∧
    SuperErrors.finishDerived w = some (.normal (.object self),w)

theorem constructed_iff {e : Entry} {self : ObjectId} {w : World} :
    e.run = some (self,w) ↔ e.Constructed self w := by
  constructor
  · intro ok
    unfold Entry.run at ok
    cases hit : e.plan.run e.heap with
    | mk status t =>
      rw [hit] at ok
      cases status <;> cases ok
      have trace := executes_iff.mp hit
      obtain ⟨_,_,_,_,_,_,_,_,_,_,stored⟩ := success trace
      refine ⟨trace,?_,?_⟩
      · rw [Delete.current,stored]
      · rw [SuperErrors.finishDerived,stored];rfl
  · rintro ⟨step,_,_⟩
    rw [Entry.run,executes_iff.mpr step]

def custom : Entry :=
  let (obj,h) := SuperErrors.initial.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  derived (put h "customThisValue" (.object obj)) (.given []) (.custom obj)

def Observe.read (h : World) (self : ObjectId) : Observe → Option V
  | .expression => some (.object self)
  | .bound => ObjectBox.lookup h Delete.thisName

theorem same_observations {e : Entry} {self : ObjectId} {w : World}
    (ok : e.Constructed self w) (what : Observe) :
    what.read w self = some (.object self) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,stored⟩ := success ok.1
  cases what with
  | expression => rfl
  | bound => exact stored

def Observe.test (what : Observe) : Option World := do
  let (self,w) ← custom.run
  let seen ← what.read w self
  guard (decide (ObjectBox.lookup w "customThisValue" = some seen))
  return w

def Observe.Passed (what : Observe) (w : World) :=
  ∃ self, custom.Constructed self w ∧ what.read w self = some (.object self) ∧
    ObjectBox.lookup w "customThisValue" = some (.object self)

theorem observed_iff {what : Observe} {w : World} :
    what.test = some w ↔ what.Passed w := by
  constructor
  · intro ok
    unfold Observe.test at ok
    obtain ⟨⟨self,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨seen,read,ok⟩ := unpack ok
    obtain ⟨_,check,done⟩ := unpack ok
    cases done
    have same := same_observations (constructed_iff.mp ran) what
    cases Option.some.inj (read.symm.trans same)
    exact ⟨_,constructed_iff.mp ran,read,of_decide_eq_true (guarded check)⟩
  · rintro ⟨_,ran,read,check⟩
    unfold Observe.test
    refine repack (constructed_iff.mpr ran) (repack read ?_)
    rw [decide_eq_true check];rfl

theorem custom_return :
    ∃ supplied allocated, ObjectBox.lookup custom.heap "customThisValue" = some (.object supplied) ∧
      custom.plan.body = .custom supplied ∧ custom.heap.nodes.length = allocated ∧
      supplied ≠ allocated ∧ ∃ w, custom.Constructed supplied w :=
  ⟨SuperErrors.initial.nodes.length,custom.heap.nodes.length,rfl,rfl,rfl,by decide,
    (custom.plan.run custom.heap).2,constructed_iff.mp rfl⟩
end JsProof.Test262.SuperCalls
