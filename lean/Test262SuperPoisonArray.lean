import Test262SuperPoisonMethods
import ObjectDefaultDerived

/-!
Default Array subclass construction uses the constructor's internal
prototype, reads newTarget.prototype, creates the corresponding array
and observes its own length. Legacy accessor reads always throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout declare)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

def arrayParent : Layout := ⟨Brand.array.ctor,Brand.array.prototype⟩
def arrayClass (annex : LayoutMode) := declare (ready annex) (some arrayParent)

def parent (id : ObjectId) (h : World) : SuperCall.Reply World Unit ObjectId :=
  match h.node id with
  | some {prototype := some ctor,..} => (.ok ctor,h)
  | _ => (.error (),h)

def arrayConstruct (msg : Text) (h : World) (fn : ObjectId) (args : List V)
    (newTarget : ObjectId) : SuperCall.Reply World Unit ObjectId :=
  if fn == arrayParent.ctor then
    match Objects.get (calls msg) h newTarget (key "prototype") (.object newTarget) h.nodes.length with
    | some (.normal (.object proto),t) =>
      match Arrays.construct (some proto) args with
      | some o =>
        let (id,w) := t.allocate o
        (.ok id,{w with extra := {w.extra with arrays := id::w.extra.arrays}})
      | none => (.error (),t)
    | _ => (.error (),h)
  else (.error (),h)

def classOps (annex : LayoutMode) (msg : Text) :
    DefaultDerived.Methods World Unit ObjectId (List V) ObjectId where
  parent := parent (arrayClass annex).1.ctor
  constructor fn := decide (fn = arrayParent.ctor)
  typeError := ()
  construct := arrayConstruct msg
  elements h _ := (.ok (),h)

def arrayRun (annex : LayoutMode) (msg : Text) (n : Nat) :=
  DefaultDerived.run (classOps annex msg) [num n] (arrayClass annex).1.ctor (arrayClass annex).2

def arrayTest (annex : LayoutMode) (msg : Text) (n expected : Nat) : Option World := do
  let (.normal id,h) := arrayRun annex msg n | none
  let (.normal len,t) ← Objects.get (calls msg) h id Assign.lengthKey (.object id)
    h.nodes.length | none
  guard (decide (len = num expected))
  return t

def ArrayPass (annex : LayoutMode) (msg : Text) (n expected : Nat) (t : World) :=
  ∃ id h, DefaultDerived.Returned (classOps annex msg) [num n] (arrayClass annex).1.ctor
      (arrayClass annex).2 id h ∧
    Get (calls msg) h id Assign.lengthKey (.object id) h.nodes.length (.normal (num expected),t)

variable {annex : LayoutMode} {msg : Text} {n expected : Nat} {t : World}

theorem parent_and_target (annex : LayoutMode) (msg : Text) :
    let (child,h) := arrayClass annex
    parent child.ctor h = (.ok arrayParent.ctor,h) ∧
      Get (calls msg) h child.ctor (key "prototype") (.object child.ctor) h.nodes.length
        (.normal (.object child.prototype),h) := by
  rcases annex with ⟨legacy,side⟩; cases legacy <;> cases side <;> exact ⟨rfl,get_iff.mpr rfl⟩

theorem array_iff : arrayTest annex msg n expected = some t ↔ ArrayPass annex msg n expected t := by
  unfold arrayTest
  constructor
  · intro ok
    cases hit : arrayRun annex msg n with
    | mk status h =>
      rw [hit] at ok
      cases status <;> try cases ok
      obtain ⟨⟨tag,_⟩,get,ok⟩ := unpack ok
      cases tag <;> try cases ok
      obtain ⟨_,length,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded length)] at get
      exact ⟨_,_,DefaultDerived.returned_iff.mp hit,get_iff.mpr get⟩
  · rintro ⟨id,h,run,read⟩
    rw [arrayRun,DefaultDerived.returned_iff.mpr run]
    dsimp only
    refine repack (get_iff.mp read) ?_
    dsimp only
    rw [decide_eq_true (Eq.refl (num expected))];rfl

theorem ArrayPass.allocated (ok : ArrayPass annex msg n expected t) :
    ∃ obj, Arrays.Constructs (some (arrayClass annex).1.prototype) [num n] (some obj) ∧
      ∃ h, h.node (arrayClass annex).2.nodes.length = some obj ∧
        Get (calls msg) h (arrayClass annex).2.nodes.length Assign.lengthKey
          (.object (arrayClass annex).2.nodes.length) h.nodes.length (.normal (num expected),t) := by
  obtain ⟨id,h,⟨fn,u,w,lookup,_,constructed,elements⟩,observed⟩ := ok
  have base := parent_and_target annex msg
  dsimp only at base
  have same := base.1.symm.trans lookup
  cases same
  dsimp only [classOps] at constructed elements
  cases elements
  rw [arrayConstruct,get_iff.mp base.2] at constructed
  dsimp only [beq_self_eq_true,ite_true] at constructed
  cases found : Arrays.construct (some (arrayClass annex).1.prototype) [num n] with
  | none => rw [found] at constructed;cases constructed
  | some obj =>
    rw [found] at constructed
    cases constructed
    refine ⟨obj,Arrays.construct_iff.mp found,_,?_,observed⟩
    exact (arrayClass annex).2.node_allocate obj
end JsProof.Test262.SuperPoison
