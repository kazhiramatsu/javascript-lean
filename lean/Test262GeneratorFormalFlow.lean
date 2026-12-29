import Test262GeneratorFormalCreate

/-!
The formal is read on first next. A declaration can use the
identifier await in a synchronous Script generator. The empty return
after a yield runs only when the generator is resumed normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorFormal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii generatorBase prototypeObject fn link data_get intrinsicHeap)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)

structure Formal where
  name : String
  argument : Number
  add : Option Number
  explicitReturn : Bool
  deriving Repr, Lean.ToExpr

def Formal.value (f : Formal) : Option V := do
  let x ← GeneratorMeta.formal f.name [f.name] [.number f.argument]
  match f.add with
  | none => return .primitive x
  | some n => CallbackScripts.add (.primitive x) (.primitive (.number n))

theorem formal (f : Formal) :
    f.value = match f.add with
      | none => some (.primitive (.number f.argument))
      | some n => CallbackScripts.add (.primitive (.number f.argument)) (.primitive (.number n)) := by
  rw [Formal.value,GeneratorMeta.formal,ite_eq_left rfl]
  cases f.add <;> rfl

def make (h : Store) (v : V) (done : Bool) := h.allocate (Reply.object ⟨v,done⟩)

def host (h : Store) (f : Formal) : Option (V × Store) := do
  let v ← f.value
  let (i,t) := make h v false
  return (.object i,t)

def resume (f : Formal) (q : YieldDelegate.Request) : Flow Formal :=
  match q.method with
  | .next => .stop (if f.explicitReturn then .returned .undef else .normal)
  | _ => .stop (GeneratorControl.injected q)

def compile (f : Formal) : Flow Formal := .perform f fun v => .pause v (resume f)

abbrev State := GeneratorPause.State Formal Store

theorem first {f : Formal} {v} (ok : f.value = some v) (h : Store) (x : V) :
    let p := make h v false
    GeneratorPause.invoke host make ⟨.start (compile f),h⟩ x =
      some (.normal p.1,⟨.paused (resume f),p.2⟩) := by
  have eq : host h f = some (.object (make h v false).1,(make h v false).2) := by
    rw [host,ok];rfl
  unfold GeneratorPause.invoke
  dsimp only [GeneratorPause.Stage.continueWith,compile]
  rw [GeneratorControl.drive,eq]
  rfl

theorem second (f : Formal) (h : Store) (x : V) :
    GeneratorPause.invoke host make ⟨.paused (resume f),h⟩ x =
      some (GeneratorPause.complete make h .undef) := by
  obtain ⟨name,arg,op,explicit⟩ := f
  cases explicit <;> rfl

def nextFn := GeneratorMeta.Method.next.id

def next (it : ObjectId) (s : State) : Option (ObjectId × State) := do
  guard (decide (data s.store it (key "next") = some (.object nextFn)))
  let (.normal i,t) ← GeneratorPause.invoke host make s .undef | none
  return (i,t)

def Stepped (it : ObjectId) (s : State) (i : ObjectId) (t : State) :=
  (∀ call, Get call s.store it (key "next") (.object it) 12 (.normal (.object nextFn),s.store)) ∧
  Generator.Resumed (GeneratorPause.ops host make .undef it) s () (.object it) (.normal i,t)

theorem stepped {it s i t} (ok : next it s = some (i,t)) : Stepped it s i t := by
  obtain ⟨_,found,ok⟩ := unpack ok
  obtain ⟨⟨r,_⟩,hit,done⟩ := unpack ok
  cases r with
  | normal =>
    cases done
    exact ⟨read (of_decide_eq_true (guarded found)),
      (GeneratorPause.resumed_iff _).mpr (GeneratorPause.observed_iff.mp hit)⟩
  | _ => cases done
end JsProof.Test262.GeneratorFormal
