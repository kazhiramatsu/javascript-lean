import Test262TypedCallbackCountZero

/-!
The shadowing property is real, and an ordinary Get would observe
it. Each intrinsic obtains a validated internal length instead. Reuse
the count induction for any permitted length, either byte order and
each constructor-factory visit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackCount
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)
open TypedCallbackLength (Installation Shadow)
open TypedCallback (FamilyZero sinkId)
open TypedArrays.Callback (Traversal)
open TypedArrays.Callback.Count (Job)

open TypedArrays.Callback.Count (Counter)

structure Done (fam : Family) (t : Trial) (k : Element) (f : Factory) (little : Bool) : Prop where
  own : Installation k t.descriptor false
  allocated :
    let s := source fam t.size
    let l := s.request.layout k f
    let j := t.job fam
    ∃ mem, Prepared s k f little mem ∧ (s.record k f).length = some t.size ∧
      TypedCallback.Inherited l j.method ∧
      (t.map = true → TypedCallback.Species l (.live (s.request.capacity k)) ∧
        j.answer = .primitive (FamilyZero fam) ∧ TypedCallback.Realized k little (zeros fam t.size)) ∧
      ∀ event ∈ j.events 0 t.size,
        event = j.event event.index ∧
        event.slot = .normal (some ((s.snapshot k f little mem).value event.index))
  visits :
    let j := t.job fam
    Traversal j.plan (j.state 0) j.plan.loop.begin 0 (j.done 0 t.size)
  count :
    let j := t.job fam
    (j.done 0 t.size).heap.extra.calls = t.expected ∧
      (j.done 0 t.size).heap.extra.writes = (if t.map then t.size else 0)
  untouched :
    let j := t.job fam
    ∀ n, TypedCallbackLength.getterCount (j.events 0 t.size) n = n

variable {fam : Family} {k : Element} {f : Factory} {flags : Features}
  {half : Bool} {t : Trial}

theorem completed (one : (source fam 1).check = true) (ok : t.check fam = true)
    (member : k ∈ fam.elements half) (off : flags.immutable = false)
    (chosen : f ∈ flags.factories) (le : Bool) : Done fam t k f le := by
  obtain ⟨bound,same,zero⟩ := of_decide_eq_true ok
  obtain ⟨input,output⟩ := expanded one bound
  have choices : (source fam t.size).options flags = flags.factories := by
    obtain ⟨x,y,z⟩ := flags
    cases off
    cases x <;> cases y <;> rfl
  rw [← choices] at chosen
  obtain ⟨mem,prepared⟩ := TypedArrayIndex.prepared input member chosen le
  refine ⟨TypedCallbackLength.installation _ _ _,
    ⟨mem,prepared,prepared.length.trans (congrArg some (length fam t.size)),
      TypedCallback.lookup _ _,?_,?_⟩,TypedArrays.Callback.Count.all (t.job fam),?_,?_⟩
  · intro mapped
    exact ⟨TypedCallback.identity _ _,congrArg Objects.Value.primitive (zero mapped),
      TypedCallback.realize output member le⟩
  · intro event hit
    obtain ⟨inside,eq⟩ := seen hit
    refine ⟨eq,?_⟩
    rw [physical prepared inside,eq]
    rfl
  · exact ⟨same.symm,rfl⟩
  · intro n
    apply TypedCallbackLength.untouched
    intro e member
    exact Nat.lt_of_lt_of_le (seen member).1 (Nat.le_trans bound (by decide))

def Passed (p : Program) : Prop :=
  ∀ flags : Features, flags.immutable = false → ∀ half little, ∀ f ∈ flags.factories,
    Visits (fun k => Done p.family p.first k f little ∧ Done p.family p.second k f little)
      (p.family.elements half)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨one,first⟩ := Bool.and_eq_true_iff.mp first
  intro flags off half little f chosen
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  exact ⟨completed one first member off chosen little,completed one last member off chosen little⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackCount
