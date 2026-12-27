import Test262ClassPrivateSharedAccess

/-!
Ordinary calls run immediately. Generator calls allocate a fresh
suspended activation with the selected lexical owner and receiver.
A single next executes the constant-return segment and completes it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

open Classes.Generators (allocate status next transition)

def ordinary (site : Site) (h : World) (i : ObjectId) (d expected : Datum) : Option World := do
  let closure ← Classes.lookup site.fn h.extra.functions
  guard (decide (closure.owner = site.owner))
  guard (decide (closure.body = returned d))
  ClassPrivateMembers.ask (applyCode site.fn i .undef h) expected

def Ordinary (site : Site) (h : World) (d expected : Datum) (t : World) :=
  Classes.lookup site.fn h.extra.functions = some ⟨site.owner,returned d⟩ ∧ d = expected ∧ h = t

def activation (site : Site) (i : ObjectId) (d : Datum) : Classes.Activation :=
  ⟨site.owner,i,.undef,generated d⟩

def completed (site : Site) (h : World) (i : ObjectId) (d : Datum) :=
  let (id,start) := allocate h (activation site i d)
  transition (transition start id .executing) id .completed

def iterate (site : Site) (h : World) (i : ObjectId) (d expected done : Datum) : Option World := do
  let (owner,body) ← Classes.lookup site.fn h.extra.generators
  guard (decide (owner = site.owner))
  guard (decide (body = generated d))
  let (id,start) := allocate h ⟨owner,i,.undef,body⟩
  let (.normal r,t) ← next applyCode start id | none
  guard (decide (r.value = expected))
  guard (decide (Datum.flag r.done = done))
  return t

def Iterated (site : Site) (h : World) (i : ObjectId) (d expected done : Datum) (t : World) :=
  Classes.lookup site.fn h.extra.generators = some (site.owner,generated d) ∧ d = expected ∧
    Datum.flag true = done ∧ t = completed site h i d

variable {site : Site} {h t : World} {i : ObjectId} {d expected done : Datum}

theorem immediate (stored : Classes.lookup site.fn h.extra.functions =
    some ⟨site.owner,returned d⟩) (i : ObjectId) :
    applyCode site.fn i .undef h = some (.normal d,h) := by
  rw [CompoundPrivate.applyCode,Classes.lexical_receiver _ _ _ _ _ _ stored]
  rfl

theorem ordinary_iff : ordinary site h i d expected = some t ↔ Ordinary site h d expected t := by
  constructor
  · intro ok
    obtain ⟨⟨owner,body⟩,closure,rest⟩ := unpack ok
    obtain ⟨_,own,rest⟩ := unpack rest
    obtain ⟨_,function,tail⟩ := unpack rest
    have holder : owner = site.owner := of_decide_eq_true (guarded own)
    have shape : body = returned d := of_decide_eq_true (guarded function)
    subst owner body
    have out := ClassPrivateMembers.ask_iff.mp tail
    cases Option.some.inj ((immediate closure i).symm.trans out)
    exact ⟨closure,rfl,rfl⟩
  · rintro ⟨stored,rfl,rfl⟩
    unfold ordinary
    refine repack stored ?_
    dsimp only
    exact repack (by rw [decide_eq_true rfl];rfl)
      (repack (by rw [decide_eq_true rfl];rfl)
        (ClassPrivateMembers.ask_iff.mpr (immediate stored i)))

theorem transition_order (site : Site) (h : World) (i : ObjectId) (d : Datum) :
    let a := activation site i d
    let (id,start) := allocate h a
    let endState := completed site h i d
    h.node id = none ∧ status start id = some (.suspendedStart a) ∧
      next applyCode start id = some (.normal ⟨d,true⟩,endState) ∧
      status endState id = some .completed ∧
      next applyCode endState id = some (.normal ⟨.undef,true⟩,endState) ∧
      ∀ address, Classes.findSlot endState address = Classes.findSlot h address := by
  let a := activation site i d
  obtain ⟨fresh,pending,_,held⟩ := Classes.Generators.suspended_start h a
  have ran := Classes.Generators.returned (v := d) applyCode (.inl pending) rfl
    (after := transition (allocate h a).2 (allocate h a).1 .executing) rfl
  exact ⟨fresh,pending,ran.1,ran.2.1,ran.2.2,held⟩

theorem iterate_iff : iterate site h i d expected done = some t ↔
    Iterated site h i d expected done t := by
  have ran := (transition_order site h i d).2.2.1
  constructor
  · intro ok
    obtain ⟨⟨owner,body⟩,stored,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    have own : owner = site.owner := of_decide_eq_true (guarded same)
    have shape : body = generated d := of_decide_eq_true (guarded valid)
    subst owner body
    obtain ⟨_,step,ok⟩ := unpack ok
    cases Option.some.inj (ran.symm.trans step)
    obtain ⟨_,value,ok⟩ := unpack ok
    obtain ⟨_,status,last⟩ := unpack ok
    cases last
    exact ⟨stored,of_decide_eq_true (guarded value),of_decide_eq_true (guarded status),rfl⟩
  · rintro ⟨stored,rfl,rfl,rfl⟩
    unfold iterate
    refine repack stored (repack (by rw [decide_eq_true rfl];rfl)
      (repack (by rw [decide_eq_true rfl];rfl) (repack ran ?_)))
    dsimp only
    rw [decide_eq_true rfl,decide_eq_true rfl]
    rfl
end JsProof.Test262.ClassPrivateShared
