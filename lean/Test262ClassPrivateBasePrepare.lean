import Test262ClassPrivateBaseBrand

/-!
Class initialization installs the method under its ordinary public name
and creates the private slot on each fresh instance. The selected
closure contributes its owner to the private reference. Its body is
interpreted by the caller with the explicit Function.prototype.call
receiver instead of the constructed instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def standard : World :=
  let ctor : Object := { properties := [(Classes.prototypeKey,.data (.object 1) false false false)] }
  ⟨[ctor,Classes.errorPrototype 0],{}⟩

def Program.decl (p : Program) : Classes.ClassDecl :=
  ⟨"C",none,[CompoundPrivate.field "p" true (.number (.ofNat p.stored)),
    CompoundPrivate.method "method" .ordinary {}]⟩

def Program.initialize (p : Program) : Option World := do
  let (.normal (),h) ← Classes.declare CompoundPrivate.applyCode standard p.decl | none
  return h

def Program.activate (p : Program) (h : World) : Option (Address × World) := do
  let (.normal i,t) ← Classes.construct CompoundPrivate.applyCode h "C" | none
  let fn ← Classes.publicMethod t i "method"
  let code ← Classes.lookup fn t.extra.functions
  let a := addr i code.owner
  guard (decide (Classes.findSlot t a = some (.field (.number (.ofNat p.stored)))))
  return (a,t)

def Active (p : Program) (h : World) (a : Address) (t : World) : Prop :=
  Classes.construct CompoundPrivate.applyCode h "C" = some (.normal a.receiver,t) ∧
  (∃ fn code, Classes.publicMethod t a.receiver "method" = some fn ∧
    Classes.lookup fn t.extra.functions = some code ∧ code.owner = a.owner) ∧
  a.label = "p" ∧ Classes.findSlot t a = some (.field (.number (.ofNat p.stored)))

variable {h t u : World} {p : Program} {a : Address} {q : Query} {serial : Nat}

theorem initialize_iff : p.initialize = some h ↔
    Classes.declare CompoundPrivate.applyCode standard p.decl = some (.normal (),h) := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,decl,next⟩ := unpack ok
    cases out <;> cases next
    exact decl
  · intro decl
    exact repack decl rfl

theorem activate_iff : p.activate h = some (a,t) ↔ Active p h a t := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,made,next⟩ := unpack ok
    cases out with
    | typeError | throwValue => cases next
    | normal i =>
      obtain ⟨fn,read,next⟩ := unpack next
      obtain ⟨code,closed,next⟩ := unpack next
      obtain ⟨_,valid,next⟩ := unpack next
      cases next
      exact ⟨made,⟨_,_,read,closed,rfl⟩,rfl,of_decide_eq_true (guarded valid)⟩
  · rintro ⟨made,⟨fn,code,read,closed,owner⟩,label,held⟩
    have eq : addr a.receiver code.owner = a := by rw [addr,owner,← label]
    unfold Program.activate
    refine repack made (repack read (repack closed ?_))
    dsimp only
    rw [eq,decide_eq_true held];rfl

theorem Active.separate (ready : Active p h a t) (bad : Failed t a.owner serial q u) :
    t.nodes.length ≠ a.receiver ∧ Classes.findSlot u a = Classes.findSlot t a := by
  constructor
  · intro same
    have hit : addr t.nodes.length a.owner = a := by rw [addr,same,← ready.2.2.1]
    have missing := bad.1
    rw [hit,ready.2.2.2] at missing
    cases missing
  · rcases bad.2 with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
end JsProof.Test262.ClassPrivateBase
