import Test262AnnexDateHookRead

/-! Single old time, one conversion, a nested setTime write, then an
outer write using the captured time. All later observations use the
updated heap. The counter is carried through both operations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateHook
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)
open DateMutation (Setup Replacement Started Replaced)
open DateHook (Clean Hook)

def Claim.ok (e : Epoch) : Claim → Bool
  | .legacy x => decide (LegacyYear.getYear e = some x)
  | .standard c => DateMutation.Claim.ok e e c

inductive Observed (w : World Nat) (i : ObjectId) (e : Epoch) : Claim → Prop where
  | legacy : YearRead w i e x → Observed w i e (.legacy x)
  | standard : DateMutation.Observed table w i e e c → Observed w i e (.standard c)

theorem observed {w : World Nat} {i e} (pre : Ready w) (obj : Holds table.realm w i e)
    {c} (ok : Claim.ok e c = true) : Observed w i e c := by
  cases c with
  | legacy => exact .legacy (year_read pre obj (of_decide_eq_true ok))
  | standard => exact .standard (DateMutation.observed pre.base obj ok)

def evaluate (p : Program) : Option Bool := do
  let e ← p.start.eval
  let prior ← DateMutation.initial e p.setup
  let input ← p.input.eval
  let _ ← numericEdit .setTime prior [input]
  let out ← LegacyYear.setYear prior (.finite p.answer)
  return (Epoch.finite p.answer).safe && p.count == 1 && p.claims.all (Claim.ok out)

def check (p : Program) := decide (evaluate p = some true)

def Executed (p : Program) (w : World Nat) : Prop :=
  ∃ init i a b prior j f c input inner converted out t,
    Construct p.start init ∧ Created table.realm w init i a ∧ Started table a i p.setup b ∧
    DateBrand.Prepared table.realm b true [.object j] c ∧ Holds table.realm c i prior ∧
    Replaced p.input input ∧ DateHook.Converted table c i j f input p.answer inner converted ∧
    Holds table.realm converted i (inner.slot prior) ∧
    YearWrite (DateHook.run i j input p.answer) [.object j] c i prior (.finite p.answer) out t ∧
    t = converted.put i out ∧ t.heap.extra = p.count ∧ Holds table.realm t i out ∧
    ∀ claim ∈ p.claims, Observed t i out claim

def Verified (p : Program) : Prop :=
  ∀ w : World Nat, Ready w → Clean table w → w.heap.extra = 0 → Executed p w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,decide_eq_true_eq,evaluate] at ok
  obtain ⟨init,initialValue,ok⟩ := bind_some_iff.mp ok
  obtain ⟨prior,initialEdit,ok⟩ := bind_some_iff.mp ok
  obtain ⟨input,expr,ok⟩ := bind_some_iff.mp ok
  obtain ⟨inner,inside,ok⟩ := bind_some_iff.mp ok
  obtain ⟨out,outside,ok⟩ := bind_some_iff.mp ok
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp (Option.some.inj ok)
  obtain ⟨small,count⟩ := Bool.and_eq_true_iff.mp both
  intro w pre clean zero
  obtain ⟨i,a,build,created,ra⟩ := DateTable.start pre.base initialValue
  obtain ⟨b,setup,frame,rb,date⟩ := DateMutation.started ra created.holds initialEdit
  have plain : Clean table b := by
    unfold Clean
    rw [frame]
    exact clean.keep created.extendsOld
  have before : Ready b :=
    (pre.preserved created.extendsOld).objects (congrArg Heap.nodes frame) rb.base.bare
  obtain ⟨j,f,c,prepared,hook,pres,rc,obj⟩ := DateHook.prepare rb plain date
  have current := before.preserved pres
  obtain ⟨d,nested,rd,held⟩ := DateHook.converted rc obj hook small inside
  have next : Ready d := current.objects (by rw [nested.nested.frame];rfl) rd.base.bare
  obtain ⟨write,last,final⟩ := year_write (args := [.object j]) (f := DateHook.run i j input p.answer)
    current obj nested.execution next held.node outside
  refine ⟨init,i,a,b,prior,j,f,c,input,inner,d,out,_,build,created,setup,prepared,obj,
    DateMutation.replaced expr,nested,held,write,rfl,?_,final,?_⟩
  · change d.heap.extra = _
    rw [nested.counter,pres.1,frame,created.extendsOld.1,zero,Nat.eq_of_beq_eq_true count]
  · intro q occurs
    exact observed last final ((Values.checked_all _ _).mp all q occurs)

theorem realized {p : Program} (ok : check p = true) : Executed p (initial 0) :=
  verified ok _ (ready 0) ⟨{},rfl,rfl,rfl⟩ rfl

end JsProof.Test262.AnnexDateHook
