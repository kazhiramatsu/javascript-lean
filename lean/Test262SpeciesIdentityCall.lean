import Test262SpeciesIdentityDerived

/-! Ordinary declaration with two arguments and a distinct local var.
The second argument is actually evaluated even when unused. A later
Symbol.species read in the body is explicit in the descriptor query. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)

structure Names where
  name : String
  owner : String
  unused : String
  localId : String
  deriving Lean.ToExpr

def functionNode (d : Names) :=
  GeneratorMeta.fn fnProto d.name 2 [GeneratorMeta.link childId true]

def prototypeNode : Object :=
  {prototype := some base,properties :=
    [(key "constructor",.data (.object parentId) true false true)]}

def declare (d : Names) :=
  ((initial.allocate (functionNode d)).2.allocate prototypeNode).2

def install (d : Names) := GlobalVar.bindFunction root (declare d) (key d.name) parentId

structure Installed (d : Names) (h : World) : Prop where
  fresh : initial.node parentId = none
  fn : (declare d).node parentId = some (functionNode d)
  proto : (declare d).node childId = some prototypeNode
  bound : ∀ call, GlobalVar.FunctionBound root call (declare d) (key d.name) parentId h

theorem installed (ok : install d = some h) : Installed d h :=
  ⟨rfl,rfl,rfl,fun get => GlobalVar.functionBound get ok⟩

def args (d : Names) (f : Family) : Env :=
  let a := (Env.mk {} []).push (key d.owner) ⟨some (.object f.id),true⟩
  let b := a.push (key d.unused) ⟨some (.symbol Constant.species.id),true⟩
  b.push (key d.localId) ⟨some .undef,true⟩

def active (d : Names) (h : World) (f : Family) :=
  let frame := args d f
  sees h root (key d.name) (.object parentId) &&
    decide (h.node parentId = some (functionNode d)) &&
    refers h f && knows h &&
    decide (frame.read (.script false) (key d.owner) = some (.object f.id) ∧
      frame.read (.script false) (key d.unused) = some (.symbol Constant.species.id))

structure Activated (d : Names) (h : World) (f : Family) : Prop where
  callee : Reads h root (key d.name) (.object parentId)
  fn : h.node parentId = some (functionNode d)
  arg : Reads h root (key f.name) (.object f.id)
  second : Knows h
  owner : ∀ strict, (args d f).read (.script strict) (key d.owner) = some (.object f.id)
  unused : ∀ strict, (args d f).read (.script strict) (key d.unused) = some (.symbol Constant.species.id)
  before : ∀ strict, (args d f).read (.script strict) (key d.localId) = some .undef
  assigned : ∀ strict, ∃ frame, (args d f).assign (.script strict) (key d.localId)
    (.object (Site.species f).getter) = some frame ∧
    frame.read (.script strict) (key d.localId) = some (.object (Site.species f).getter)

theorem activated (ok : active d h f = true) : Activated d h f := by
  obtain ⟨a,frame⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,second⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨c,first⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨lookup,fn⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨owner,unused⟩ := of_decide_eq_true frame
  exact ⟨seen lookup,of_decide_eq_true fn,seen first,known second,fun _ => owner,fun _ => unused,
    fun _ => TopLevel.read_head _ _ _ _,fun _ =>
      ⟨_,TopLevel.assign_head _ _ _ _ _,TopLevel.read_head _ _ _ _⟩⟩

end JsProof.Test262.SpeciesIdentity
