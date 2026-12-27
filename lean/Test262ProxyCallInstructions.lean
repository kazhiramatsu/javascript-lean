import Test262ProxyCallArguments
import ObjectPrototype

/-!
Trap-local declarations write their hoisted binding. A captured variable
may be updated only through an unshadowed outer cell. SetPrototypeOf
on the target performs an actual ordinary prototype transition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Effect := List Event × Frame

def assignOuter (f : Frame) (x : String) (v : Term) : Option Frame := do
  guard (lookup f.locals x).isNone
  let t ← f.store.assign x (← f.evaluate v)
  return {f with store := t}

def writeHere (f : Frame) (x : String) (v : Term) : Option Frame := do
  let env ← change f.locals x (← f.evaluate v)
  return {f with locals := env}

def changeParent (f : Frame) (x y : String) : Option Frame := do
  let _ ← f.target x
  let parent ← f.owner y
  let base ← f.store.ordinary parent
  guard (base.prototype.isNone || base.prototype == some 0)
  let (.normal true,h) ← Prototypes.set f.store.heap f.store.target (some parent) | none
  return {f with store := {f.store with heap := h}}

def instruction (f : Frame) : Inner → Option Effect
  | .assign x v => do return ([],← assignOuter f x v)
  | .bind x v => do return ([],← writeHere f x v)
  | .check a => do return ([← observe f a],f)
  | .reparent x y => do return ([],← changeParent f x y)

inductive Instruction (f : Frame) : Inner → Effect → Prop where
  | assign : assignOuter f x v = some t → Instruction f (.assign x v) ([],t)
  | bind : writeHere f x v = some t → Instruction f (.bind x v) ([],t)
  | check : Verified f a e → Instruction f (.check a) ([e],f)
  | reparent : changeParent f x y = some t → Instruction f (.reparent x y) ([],t)

theorem instruction_iff {f c out} : instruction f c = some out ↔ Instruction f c out := by
  constructor
  · intro ok
    cases c with
    | assign =>
      rw [instruction] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .assign hit
    | bind =>
      rw [instruction] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .bind hit
    | check =>
      rw [instruction] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .check (observe_iff.mp hit)
    | reparent =>
      rw [instruction] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .reparent hit
  · intro ok
    cases ok with
    | assign hit | bind hit | reparent hit => rw [instruction]; exact repack hit rfl
    | check hit => rw [instruction]; exact repack (observe_iff.mpr hit) rfl

def perform : Frame → List Inner → Option Effect
  | f,[] => some ([],f)
  | f,c::cs => do
    let (es,g) ← instruction f c
    let (tail,t) ← perform g cs
    return (es ++ tail,t)

inductive Performed : Frame → List Inner → Effect → Prop where
  | done : Performed f [] ([],f)
  | more : Instruction f c (es,g) → Performed g cs (tail,t) →
      Performed f (c::cs) (es ++ tail,t)

theorem perform_iff {f cs out} : perform f cs = some out ↔ Performed f cs out := by
  constructor
  · intro ok
    induction cs generalizing f out with
    | nil => cases ok; exact .done
    | cons c cs ih =>
      rw [perform] at ok
      obtain ⟨⟨es,g⟩,hit,ok⟩ := unpack ok
      obtain ⟨⟨tail,t⟩,rest,ok⟩ := unpack ok
      cases ok
      exact .more (instruction_iff.mp hit) (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | more hit _ ih => rw [perform]; refine repack (instruction_iff.mpr hit) ?_; exact repack ih rfl
end JsProof.Test262.ProxyCall
