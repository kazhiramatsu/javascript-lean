import Test262TemporalRelationsData

/-!
Declare every let or const in one lexical environment before
initializing the first. Preserve previously initialized cells, the
remaining temporal dead zones and the original global object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)

open TemporalDay (unique found vacant stays)

def kind (writable : Bool) : TopLevel.Kind := if writable then .mutable else .constant

def Bound (writable : Bool) (e : Env) (k : Key) (i : ObjectId) :=
  found e k = some ⟨some (.object i),writable⟩

structure Pending (writable : Bool) (e : Env) (ks : List Key) : Prop where
  fresh : unique ks
  waiting : ∀ k, k ∈ ks → found e k = some ⟨none,writable⟩

inductive Declare (g : Goal) (writable : Bool) : Env → List Key → Env → Prop where
  | done : Declare g writable e [] e
  | more : e.declare g k (kind writable) = some h → Declare g writable h ks u →
      Declare g writable e (k::ks) u

variable {ks : List Key} {k q : Key} {e h : Env} {writable : Bool} {i : ObjectId}

theorem declare (g : Goal) (writable : Bool) (different : unique ks) (empty : vacant e ks) :
    ∃ h, Declare g writable e ks h ∧ Pending writable h ks ∧ stays e h ∧ h.target = e.target := by
  induction ks generalizing e with
  | nil => exact ⟨e,.done,⟨rfl,fun _ h => nomatch h⟩,fun _ _ h => h,rfl⟩
  | cons k ks ih =>
    obtain ⟨notin,rest⟩ := Bool.and_eq_true_iff.mp different
    have sep : k ∉ ks := of_decide_eq_true notin
    have free := empty k List.mem_cons_self
    let a := e.push k ⟨none,writable⟩
    have first : e.declare g k (kind writable) = some a := by
      unfold found at free
      simp only [Env.declare,free]
      unfold a
      cases g <;> cases writable <;> rfl
    have more : vacant a ks := by
      intro j hj
      have ne : k ≠ j := fun eq => sep (eq.symm ▸ hj)
      change TopLevel.find j ((k,_)::e.locals) = none
      rw [TopLevel.find_other _ ne]
      exact empty j (List.mem_cons_of_mem _ hj)
    obtain ⟨h,tail,pending,keep,target⟩ := ih rest more
    refine ⟨h,.more first tail,⟨different,?_⟩,?_,target⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | present
      · exact keep _ _ (TopLevel.find_head _ _ _)
      · exact pending.waiting j present
    · intro j c hc
      have ne : k ≠ j := by
        intro eq
        subst j
        rw [free] at hc
        contradiction
      exact keep _ _ ((TopLevel.find_other _ ne _).trans hc)

theorem Bound.read (g : Goal) (b : Bound writable e k i) : e.read g k = some (.object i) := by
  unfold Bound found at b
  simp only [Env.read,b]

structure Initialized (g : Goal) (writable : Bool) (e : Env) (k : Key)
    (i : ObjectId) (h : Env) : Prop where
  tdz : e.read g k = none
  init : e.initialize k (.object i) = some h
  now : Bound writable h k i
  keeps : ∀ {q j}, Bound writable e q j → Bound writable h q j
  target : h.target = e.target

theorem Pending.start (g : Goal) (p : Pending writable e (k::ks)) (i : ObjectId) :
    ∃ h, Initialized g writable e k i h ∧ Pending writable h ks := by
  have wait := p.waiting k List.mem_cons_self
  obtain ⟨sep,more⟩ := Bool.and_eq_true_iff.mp p.fresh
  have fresh : k ∉ ks := of_decide_eq_true sep
  let h := e.push k ⟨some (.object i),writable⟩
  refine ⟨h,⟨?_,?_,TopLevel.find_head _ _ _,?_,rfl⟩,more,?_⟩
  · unfold found at wait
    simp only [Env.read,wait]
  · unfold found at wait
    rw [Env.initialize,wait]; rfl
  · intro q j b
    have ne : k ≠ q := by
      intro eq
      subst q
      unfold Bound at b
      rw [wait] at b
      cases b
    exact (TopLevel.find_other _ ne _).trans b
  · intro q hj
    have ne : k ≠ q := fun eq => fresh (eq.symm ▸ hj)
    exact (TopLevel.find_other _ ne _).trans (p.waiting q (List.mem_cons_of_mem _ hj))

end JsProof.Test262.TemporalRelations
