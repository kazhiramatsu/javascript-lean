import Test262StringPatternTemplateRun
import Test262StringPatternFields
import ObjectStringCallbackRest

/-! Both sources are non-strict Scripts. Declare var names before
assigning the Script this value. Method calls observe the very same
global object through the stored var property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (initial)
open TopLevel (Env)

structure Result where
  name : String
  value : Text
  deriving Lean.ToExpr

def root : Env := ⟨(initial.node globalId).getD {},[]⟩
def scriptThis := (TopLevel.Goal.script false).thisValue globalId

def declare (env : Env) : Option Result → Option Env
  | none => some env
  | some r => env.declare (.script false) (key r.name) .variable

def setup (name : String) (result : Option Result) : Option World := do
  let a ← root.declare (.script false) (key name) .variable
  let b ← declare a result
  let u ← b.assign (.script false) (key name) scriptThis
  return initial.setNode globalId u.target

def Prepared (name : String) (result : Option Result) (w : World) :=
  initial.node globalId = some root.target ∧ scriptThis = .object globalId ∧
  ∃ a b u, root.declare (.script false) (key name) .variable = some a ∧
    declare a result = some b ∧ b.assign (.script false) (key name) scriptThis = some u ∧
    w = initial.setNode globalId u.target ∧ w.node globalId = some u.target

theorem prepared (ok : setup name result = some w) : Prepared name result w := by
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,write,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨rfl,rfl,a,b,u,first,second,write,rfl,Heap.node_setNode (old := root.target) rfl _⟩

def globalRead (name : String) : RegExpMatch.Lookup := ⟨globalId,key name,.object globalId⟩

def store (h : World) (s : Text) : Option Result → Option World
  | none => some h
  | some r => do
    let o ← h.node globalId
    let env := Env.mk o []
    let t ← env.assign (.script false) (key r.name) (StringPatternReplace.text s)
    let w := h.setNode globalId t.target
    guard ((RegExpMatch.Lookup.mk globalId (key r.name) (StringPatternReplace.text r.value)).check w)
    return w

inductive Observed (h : World) (s : Text) : Option Result → World → Prop where
  | normal : Observed h s none h
  | asserted {r : Result} {t : Env} : h.node globalId = some o →
      (Env.mk o []).assign (.script false) (key r.name) (StringPatternReplace.text s) = some t →
      (RegExpMatch.Lookup.mk globalId (key r.name) (StringPatternReplace.text r.value)).Read
        (h.setNode globalId t.target) →
      Observed h s (some r) (h.setNode globalId t.target)

theorem observed (ok : store h s result = some u) : Observed h s result u := by
  cases result with
  | none => cases ok; exact .normal
  | some =>
    obtain ⟨o,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,write,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,asserted,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .asserted read write (RegExpMatch.Lookup.read (GeneratorMeta.guarded asserted))

end JsProof.Test262.StringReplaceThis
