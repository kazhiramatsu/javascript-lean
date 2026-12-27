import Test262ClassPrivateOrderRealm

/-!
The getter calls new C(this). Its arrow has captured the method's
receiver, not the object bearing the getter. Base returns that argument.
The existing class-stamping machine puts the derived private field on it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

def argument (h : World) (a : Address) : Classes.Stamp.World :=
  {heap := {h with extra := {h.extra with locals := [("<receiver>",a.receiver)]}}}

def restore (h t : World) : World :=
  {t with extra := {t.extra with locals := h.extra.locals}}

def request : Classes.Stamp.New := ⟨"C",some "<receiver>"⟩

def adopt (value : Text) (h : World) (a : Address) : Option World := do
  let (.normal id,w) ← Classes.Stamp.construct (Subject.stamp value).classes
    (argument h a) request | none
  guard (decide (id = a.receiver))
  let t := restore h w.heap
  guard (decide (Classes.findSlot t a = some (.field .undef)))
  return t

def Adopted (value : Text) (h : World) (a : Address) (t : World) :=
  ∃ w, Classes.Stamp.Constructed (Subject.stamp value).classes (argument h a) request
      (.normal a.receiver,w) ∧ Classes.findSlot t a = some (.field .undef) ∧ t = restore h w.heap

variable {a : Address} {h t : World} {value : Text}

theorem construct_iff {defs w q out} :
    Classes.Stamp.construct defs w q = some out ↔ Classes.Stamp.Constructed defs w q out := by
  constructor
  · exact Classes.Stamp.constructed
  · intro ok
    cases ok with
    | result plan ran done => exact repack plan (repack ran done)

theorem adopt_iff : adopt value h a = some t ↔ Adopted value h a t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,found,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded same)] at ran
    exact ⟨_,construct_iff.mp ran,of_decide_eq_true (guarded found),rfl⟩
  · rintro ⟨_,ran,found,rfl⟩
    refine repack (construct_iff.mpr ran) ?_
    exact repack (by rw [decide_eq_true (Eq.refl _)];rfl)
      (repack (by rw [decide_eq_true found];rfl) rfl)

theorem Adopted.branded (ok : Adopted value h a t) :
    Classes.findSlot t a = some (.field .undef) ∧ t.extra.locals = h.extra.locals := by
  obtain ⟨_,_,present,rfl⟩ := ok
  exact ⟨present,rfl⟩

theorem Adopted.derived {plan : Classes.Stamp.Plan} {layer : Classes.Layer}
    (ok : Adopted value h a t)
    (staged : Classes.Stamp.staged (argument h a) (Subject.stamp value).classes request = some plan)
    (child : plan.child = some layer) :
    ∃ before after, plan.baseCall (argument h a) = some (.normal a.receiver,before) ∧
      Classes.Stamp.installLayer a.receiver before.heap layer = some (.normal (),after) ∧
      t = restore h after := by
  obtain ⟨_,constructed,_,rfl⟩ := ok
  obtain ⟨_,_,base,installed,rfl⟩ := constructed.derived staged child
  exact ⟨_,_,base,installed,rfl⟩
end JsProof.Test262.ClassPrivateOrder
