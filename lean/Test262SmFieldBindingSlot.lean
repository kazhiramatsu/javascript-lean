import Test262SmFieldBindingProperty

/-!
Evaluate a public field value now or allocate an arrow closing over the environment. The stored value is available through ordinary Get. Arrow identity survives field installation on a live receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

structure Slot where
  heap : Store
  receiver : Nat
  value : V

def save (h : Store) (i : Nat) (v : V) : Option Slot := do pure ⟨← put h i v,i,v⟩

def Saved (h : Store) (i : Nat) (v : V) (slot : Slot) :=
  slot.receiver = i ∧ slot.value = v ∧ NewField h i v slot.heap

theorem save_iff {h i v slot} : save h i v = some slot ↔ Saved h i v slot := by
  constructor
  · intro done
    obtain ⟨t,changed,eq⟩ := unpack done
    cases eq
    exact ⟨rfl,rfl,put_iff.mp changed⟩
  · cases slot with
    | mk heap receiver value =>
      rintro ⟨rfl,rfl,changed⟩
      exact repack (put_iff.mpr changed) rfl

def normal : Option EvalResult.Completion → Option V
  | some (.normal v) => some v
  | _ => none

theorem normal_iff {x v} : normal x = some v ↔ x = some (.normal v) := by
  cases x with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some c =>
    cases c with
    | normal u => exact ⟨fun h => by cases h;rfl,fun h => by cases h;rfl⟩
    | _ => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩

def init (p : Case) (ph : Phase) (i : Nat) (h : Store) : Option Slot := do
  if p.deferred then save (h.allocate arrow).2 i (.object h.nodes.length)
  else save h i (← normal (run p.term (p.frame ph)))

def Initialized (p : Case) (ph : Phase) (i : Nat) (h : Store) (slot : Slot) : Prop :=
  if p.deferred then Saved (h.allocate arrow).2 i (.object h.nodes.length) slot
  else ∃ v, Resolves (p.frame ph) p.term (.normal v) ∧ Saved h i v slot

theorem init_iff {p ph i h slot} : init p ph i h = some slot ↔ Initialized p ph i h slot := by
  unfold init Initialized
  split
  · exact save_iff
  · constructor
    · intro done
      obtain ⟨v,value,put⟩ := unpack done
      exact ⟨v,run_iff.mp (normal_iff.mp value),save_iff.mp put⟩
    · rintro ⟨v,value,stored⟩
      exact repack (normal_iff.mpr (run_iff.mpr value)) (save_iff.mpr stored)

theorem Initialized.data {p ph i h slot} (ok : Initialized p ph i h slot) :
    slot.receiver = i ∧
    Get deny slot.heap i k (.object i) 1 (.normal slot.value,slot.heap) := by
  have present : ∀ (t : Store) v, Saved t i v slot →
      slot.receiver = i ∧ Get deny slot.heap i k (.object i) 1 (.normal slot.value,slot.heap) := by
    rintro t v ⟨who,id,hit⟩
    obtain ⟨_,_,_,_,_,_,get,_⟩ := hit.effects
    rw [id]
    exact ⟨who,get⟩
  unfold Initialized at ok
  split at ok
  · exact present _ _ ok
  · obtain ⟨_,_,saved⟩ := ok
    exact present _ _ saved

theorem Initialized.captures {p ph i h slot} (ok : Initialized p ph i h slot)
    (later : p.deferred = true) (live : h.node i = some old) :
    slot.value = .object h.nodes.length ∧ slot.heap.node h.nodes.length = some arrow := by
  unfold Initialized at ok
  rw [ite_eq_left later] at ok
  obtain ⟨o,found,missing,_,set⟩ := ok.2.2
  have allocated := h.node_allocate arrow
  have ne : h.nodes.length ≠ i := by
    intro eq
    rw [← eq,(newlyNamed h).1] at live
    cases live
  exact ⟨ok.2.1,by rw [set,Heap.node_setNode_other _ ne];exact allocated⟩

end JsProof.Test262.SmFieldBinding
