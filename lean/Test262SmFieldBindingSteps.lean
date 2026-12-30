import Test262SmFieldBindingSlot

/-!
The static slot is initialized once while the enclosing binding is uninitialized. Each new expression allocates a distinct receiver and initializes its field with the current captured environment. Reading an arrow evaluates its body only upon call.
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

def instanceSlot (p : Case) (ph : Phase) (h : Store) : Option Slot := do
  let (id,h) ← make h ctor
  init p ph id h

def Instance (p : Case) (ph : Phase) (h : Store) (slot : Slot) :=
  ∃ i t, SmSuperSpread.Built false [] h [] ctor i t ∧ Initialized p ph i t slot

theorem instance_iff {p ph h s} : instanceSlot p ph h = some s ↔ Instance p ph h s := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,made,filled⟩ := unpack ok
    exact ⟨i,t,make_iff.mp made,init_iff.mp filled⟩
  · rintro ⟨_,_,made,filled⟩
    exact repack (make_iff.mpr made) (init_iff.mpr filled)

def Stored (p : Case) (ph : Phase) (i : Nat) (h : Store) (slot : Slot) :=
  Get deny slot.heap i k (.object i) 1 (.normal slot.value,slot.heap) ∧
    (p.deferred = true → slot.value = .object h.nodes.length ∧ slot.heap.node h.nodes.length = some arrow) ∧
    (p.deferred = false → Resolves (p.frame ph) p.term (.normal slot.value))

theorem stored {p ph i h slot} (ok : Initialized p ph i h slot) (atReceiver : h.node i = some o) :
    Stored p ph i h slot := by
  refine ⟨ok.data.2,fun yes => ok.captures yes atReceiver,?_⟩
  intro now
  unfold Initialized at ok
  rw [now,ite_eq_right (by decide : false ≠ true)] at ok
  obtain ⟨_,read,_,value,_⟩ := ok
  rw [value];exact read

theorem Instance.effects {p ph h s} (ok : Instance p ph h s) :
    ∃ proto t, Get deny h ctor (key "prototype") (.object ctor) h.nodes.length (.normal proto,h) ∧
      h.node s.receiver = none ∧ h.allocate (FunctionNew.Base.fresh 0 proto) = (s.receiver,t) ∧
      Stored p ph s.receiver t s := by
  obtain ⟨i,t,created,filled⟩ := ok
  obtain ⟨proto,read,allocated,fresh⟩ := made created
  have node := (FunctionNew.Base.entered_at allocated).2.1
  rw [filled.data.1]
  exact ⟨proto,t,read,fresh,allocated,stored filled node⟩

def check (p : Case) (ph : Phase) (slot : Slot) : Bool :=
  if p.deferred then decide (run p.term (p.frame ph) = some (.normal (.object ctor)))
  else Properties.same slot.value (.object ctor)

def Observed (p : Case) (ph : Phase) (s : Slot) : Prop :=
  if p.deferred then Resolves (p.frame ph) p.term (.normal (.object ctor))
  else Properties.same s.value (.object ctor) = true

theorem check_iff {p ph s} : check p ph s = true ↔ Observed p ph s := by
  unfold check Observed
  split
  · exact decide_eq_true_iff.trans run_iff
  · exact Iff.rfl

-- Static initialization occurs before InitializeBinding on the outer
-- declaration. Instance initialization is repeated on each construction.
def first (p : Case) :=
  if p.onClass then init p .pending ctor p.initial
  else instanceSlot p .bound p.initial

def First (p : Case) (s : Slot) : Prop :=
  if p.onClass then Initialized p .pending ctor p.initial s else Instance p .bound p.initial s

theorem first_iff {p s} : first p = some s ↔ First p s := by
  unfold first First
  split
  · exact init_iff
  · exact instance_iff

theorem First.readable {p s} (ok : First p s) :
    if p.onClass then Stored p .pending ctor p.initial s else ∃ t, Stored p .bound s.receiver t s := by
  unfold First at ok
  split at ok
  · next stat => rw [ite_eq_left stat];exact stored ok (pair p).1
  · next inst =>
    obtain ⟨_,t,_,_,_,completed⟩ := ok.effects
    rw [ite_eq_right inst];exact ⟨t,completed⟩

def again (p : Case) (s : Slot) :=
  if p.onClass then some s else instanceSlot p .cleared s.heap

def Second (p : Case) (s t : Slot) : Prop :=
  if p.onClass then t = s else Instance p .cleared s.heap t

theorem again_iff {p s t} : again p s = some t ↔ Second p s t := by
  unfold again Second
  split
  · exact ⟨fun h => (Option.some.inj h).symm,fun h => h ▸ rfl⟩
  · exact instance_iff

end JsProof.Test262.SmFieldBinding
