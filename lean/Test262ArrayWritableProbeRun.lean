import Test262ArrayWritableProbeCalls

/-!
After verifyWritable restores the backing field, verifyProperty
compares the actual accessor flags, tests for-in visibility and
attempts deletion on the receiver. The separate finally clause
removes the configurable prototype element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWritableProbe
open Objects Values ForIn
open ArrayLengthRestore (Memory)
open ArrayPrototypePair (setup Built cleanup Clean)
open Arrays.Barrier (value)
open PlainReceiver (wrote wrote_iff)

def accessor := Descriptor.accessor (some 8) (some 9) false false

def descriptor (p : Program) (h : Memory) : Option Bool := do
  let o ← h.node 1
  let (ks,_) ← run still 20 h (start 1)
  return decide (o.own p.key = some accessor) &&
    decide (o.own p.back = some (.fresh (value p.stored))) &&
    decide (Arrays.lengthOf o = some (p.index+1,true)) &&
    decide (ForInGuard.count o ((Nat.toDigits 10 p.index).map Char.toNat) ks = 0) &&
    decide (Deletion.remove h 1 p.key = some (.normal false,h)) &&
    decide (p.enumerable = false) && decide (p.configurable = false)

def Confirmed (p : Program) (h : Memory) : Prop :=
  ∃ o ks, h.node 1 = some o ∧ o.own p.key = some accessor ∧
    o.own p.back = some (.fresh (value p.stored)) ∧ Arrays.lengthOf o = some (p.index+1,true) ∧
    Walk still h (start 1) ks h ∧ ((Nat.toDigits 10 p.index).map Char.toNat) ∉ ks ∧
    Deletion.Removed h 1 p.key (.normal false,h) ∧
    p.enumerable = false ∧ p.configurable = false

theorem confirmed {p h} (ok : descriptor p h = some true) : Confirmed p h := by
  obtain ⟨o,node,rest⟩ := unpack ok
  obtain ⟨⟨ks,t⟩,ran,done⟩ := unpack rest
  have walk := sound ran
  cases walk.unchanged
  obtain ⟨step,c⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
  obtain ⟨step,e⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨step,no⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨step,n⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨step,len⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp step
  have own : o.own p.key = some accessor := of_decide_eq_true a
  refine ⟨o,ks,node,own,of_decide_eq_true b,of_decide_eq_true len,walk,?_,
    Deletion.remove_iff.mp (of_decide_eq_true no),of_decide_eq_true e,of_decide_eq_true c⟩
  intro mem
  let q := (Nat.toDigits 10 p.index).map Char.toNat
  have visible := ((walk.exact 1).2.2 q).mp mem
  have zero : ForInGuard.count o q ks = 0 := of_decide_eq_true n
  have present : (o.own p.key).isSome = true := by rw [own];rfl
  have one := (ForInGuard.tally o walk q).2.mpr ⟨visible,present⟩
  rw [zero] at one
  cases one

def observe (p : Program) : Option Bool := do
  let h ← setup true p.inherited p.index
  let t ← wrote (call p) h 1 p.key (value p.stored) 4
  let z ← probe p t
  let ok ← descriptor p z
  let _ ← cleanup z p.index
  return ok

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) : Prop :=
  ∃ h t z final, Built true p.inherited p.index h ∧
    Set (call p) h 1 p.key (value p.stored) (.object 1) 4 (.normal true,t) ∧
    Probed p t z ∧ Confirmed p z ∧ Clean z p.index final

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some true := of_decide_eq_true ok
  obtain ⟨h,built,step⟩ := unpack result
  obtain ⟨t,write,step⟩ := unpack step
  obtain ⟨z,wr,step⟩ := unpack step
  obtain ⟨b,fields,step⟩ := unpack step
  obtain ⟨last,exit,done⟩ := unpack step
  cases done
  exact ⟨h,t,z,last,ArrayPrototypePair.setup_iff.mp built,wrote_iff.mp write,probed wr,
    confirmed fields,ArrayPrototypePair.clean exit⟩

end JsProof.Test262.ArrayWritableProbe
