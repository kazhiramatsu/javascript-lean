import Test262ClassFieldKeysConversion

/-!
Ordinary configurable, enumerable and writable data fields. A Symbol
requires an own enumerable descriptor, while string names must also
participate in for-in. Both kinds share write, restore and delete.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

variable {S : Type}

def Visible (h : Heap S) (id : ObjectId) : Key → Prop
  | .string s => Properties.Enumerates h id (.string s)
  | .symbol s => ∃ o d, h.node id = some o ∧ o.own (.symbol s) = some d ∧ d.enumerable = true

def Tested (call : Calls S) (h : Heap S) (id : ObjectId) (k : Key) (old sample : V)
    (t : Heap S) : Prop :=
  ∃ o ready restored final, h.node id = some o ∧ o.own k = some (.fresh old) ∧
    Get call h id k (.object id) 1 (.normal old,h) ∧ Visible h id k ∧
    Properties.WriteProbe call h id k old sample true ready ∧
    ready.node id = some restored ∧ restored.own k = some (.fresh old) ∧
    Properties.delete ready id k = some (.normal true,t) ∧
    t.node id = some final ∧ final.own k = none

variable {h t : Heap S} {id : ObjectId} {k : Key} {o : Object} {old test : V}

theorem tested (call : Calls S) (node : h.node id = some o)
    (hit : o.own k = some (.fresh old)) :
    Tested call h id k old test (CopyScripts.probe h id o k old test) := by
  cases k with
  | string _ => exact CopyScripts.verify_sound call (CopyScripts.verified_iff.mpr ⟨o,node,hit,rfl⟩)
  | symbol s =>
    let k := Key.symbol s
    let changed := o.put k (.fresh test)
    let during := h.setNode id changed
    let restored := changed.put k (.fresh old)
    let ready := during.setNode id restored
    have first : during.node id = some changed := Heap.node_setNode node _
    have now : changed.own k = some (.fresh test) := o.own_put _ _
    have last : ready.node id = some restored := Heap.node_setNode first _
    have again : restored.own k = some (.fresh old) := changed.own_put _ _
    have wrote : Properties.WriteProbe call h id k old test true ready :=
      ⟨during,test,⟨_,.own node hit,.data (.replace node hit)⟩,⟨_,.own first now,.data⟩,
        (Properties.same_iff _ _).mpr rfl,.inl ⟨rfl,⟨_,.own first now,.data (.replace first now)⟩⟩⟩
    obtain ⟨deleted,final,missing⟩ := Properties.delete_present last again rfl
    exact ⟨o,ready,restored,_,node,hit,⟨_,.own node hit,.data⟩,⟨o,_,node,hit,rfl⟩,wrote,last,
      again,deleted,final,missing⟩

theorem symbol_not_enumerated {s : SymbolId} :
    ¬ Properties.Enumerates h id (.symbol s) := by
  intro bad
  generalize eq : Key.symbol s = k at bad
  induction bad with
  | own => cases eq
  | parent _ _ _ _ ih => exact ih eq

def missing (h : World) (id : ObjectId) (x : Label) : Option Unit := do
  let k ← x.resolve h
  let o ← h.node id
  guard (decide (o.own k = none))

def Absent (h : World) (id : ObjectId) (x : Label) : Prop :=
  ∃ k o, x.resolve h = some k ∧ h.node id = some o ∧ o.own k = none

theorem missing_iff {u : World} {x : Label} :
    missing u id x = some () ↔ Absent u id x := by
  constructor
  · intro ok
    obtain ⟨_,label,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    exact ⟨_,_,label,node,of_decide_eq_true (guarded ok)⟩
  · rintro ⟨_,_,label,node,gone⟩
    refine repack label (repack node ?_)
    rw [decide_eq_true gone]
    rfl
end JsProof.Test262.ClassFieldKeys
