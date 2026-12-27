import Test262ClassPrivateBaseCatch

/-!
A strict class method is invoked with the supplied primitive as its
this argument. Its slot address is keyed by the closure owner and the
coerced receiver. A wrong brand or nullish base triggers the handler.
Every assert.throws checks the constructor of the rethrown exception.
Symbols use a fresh ordinal supplied by the enclosing sequence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

structure State where
  heap : World
  count : Nat
  serial : Nat

def step (p : Program) (s : State) (q : Query) : Option State := do
  guard (decide (p.write = q.value.isSome))
  let (a,h) ← p.activate s.heap
  let first ← inc s.count
  let second ← inc first
  let stopped ← failure h a.owner s.serial q
  let third ← inc second
  isInstance stopped
  let t ← raise stopped
  guard (decide (third = q.count))
  return ⟨t,third,s.serial+1⟩

def Step (p : Program) (s : State) (q : Query) (u : State) :=
  p.write = q.value.isSome ∧
  ∃ a h first second stopped,
    Active p s.heap a h ∧
    Increments s.count first ∧ Increments first second ∧
    Failed h a.owner s.serial q stopped ∧
    Increments second u.count ∧ Caught stopped ∧ Raised stopped u.heap ∧
    u.count = q.count ∧ u.serial = s.serial+1

def runAll (p : Program) (s : State) : List Query → Option State
  | [] => some s
  | q::qs => (step p s q).bind fun t => runAll p t qs

inductive Runs (p : Program) : State → List Query → State → Prop where
  | done (s) : Runs p s [] s
  | next {s t u q qs} : Step p s q t → Runs p t qs u → Runs p s (q::qs) u

variable {p : Program} {s t u : State} {q : Query} {qs : List Query}

theorem step_iff : step p s q = some u ↔ Step p s q u := by
  constructor
  · intro ok
    obtain ⟨_,format,ok⟩ := unpack ok
    obtain ⟨⟨a,h⟩,entry,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    obtain ⟨_,bad,ok⟩ := unpack ok
    obtain ⟨_,third,ok⟩ := unpack ok
    obtain ⟨⟨⟩,caught,ok⟩ := unpack ok
    obtain ⟨_,raised,ok⟩ := unpack ok
    obtain ⟨_,count,done⟩ := unpack ok
    cases done
    exact ⟨of_decide_eq_true (guarded format),a,h,_,_,_,activate_iff.mp entry,
      inc_iff.mp first,inc_iff.mp second,failure_iff.mp bad,inc_iff.mp third,
      instance_iff.mp caught,raise_iff.mp raised,of_decide_eq_true (guarded count),rfl⟩
  · rintro ⟨format,_,_,_,_,_,entry,first,second,bad,third,caught,raised,count,serial⟩
    unfold step
    refine repack (by rw [decide_eq_true format];rfl) (repack (activate_iff.mpr entry)
      (repack (inc_iff.mpr first) (repack (inc_iff.mpr second) (repack (failure_iff.mpr bad)
      (repack (inc_iff.mpr third) (repack (instance_iff.mpr caught)
      (repack (raise_iff.mpr raised) ?_)))))))
    rw [decide_eq_true count,← serial];rfl

theorem Step.counted (ok : Step p s q t) :
    q.count = s.count + 3 ∧ t.count = s.count + 3 ∧ t.serial = s.serial+1 := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,_,⟨_,third⟩,_,_,count,serial⟩ := ok
  exact ⟨count.symm.trans third,third,serial⟩

theorem Step.untouched (ok : Step p s q t) :
    ∃ a h, Active p s.heap a h ∧ h.nodes.length ≠ a.receiver ∧
      Classes.findSlot t.heap a = some (.field (.number (.ofNat p.stored))) := by
  obtain ⟨_,a,h,_,_,_,entry,_,_,bad,_,_,raised,_⟩ := ok
  obtain ⟨different,preserved⟩ := entry.separate bad
  exact ⟨a,h,entry,different,(raised.kept a).trans (preserved.trans entry.2.2.2)⟩

theorem runAll_iff : runAll p s qs = some u ↔ Runs p s qs u := by
  induction qs generalizing s with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact .done _
    · intro ok
      cases ok
      rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨t,first,next⟩ := unpack ok
      exact .next (step_iff.mp first) (ih.mp next)
    · intro ok
      cases ok with
      | next first next => exact repack (step_iff.mpr first) (ih.mpr next)

theorem Runs.counted (ok : Runs p s qs u) :
    u.count = s.count + qs.length * 3 ∧ u.serial = s.serial + qs.length := by
  induction ok with
  | done => rw [List.length_nil,Nat.zero_mul];exact ⟨rfl,rfl⟩
  | @next s t u q qs first _ ih =>
    rw [ih.1,ih.2,first.counted.2.1,first.counted.2.2,List.length_cons,Nat.succ_mul,
      Nat.add_assoc,Nat.add_assoc,Nat.add_comm 3,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩
end JsProof.Test262.ClassPrivateBase
