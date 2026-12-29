import Test262TemporalDayStep

/-!
Instantiate all the lexical constants before evaluating any initializer.
The invariant records the still uninitialized suffix, including forward
references. Every previously initialized binding is immutable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)

def keys : List Statement → List Key
  | [] => []
  | .create id _ :: rest => key id :: keys rest
  | .test .. :: rest => keys rest

def unique : List Key → Bool
  | [] => true
  | k::ks => decide (k ∉ ks) && unique ks

def found (e : Env) (k : Key) := TopLevel.find k e.locals
def bound (e : Env) (k : Key) (v : Objects.Value) := found e k = some ⟨some v,false⟩
def vacant (e : Env) (ks : List Key) := ∀ k, k ∈ ks → found e k = none
def stays (e f : Env) := ∀ k c, found e k = some c → found f k = some c

structure Pending (e : Env) (ks : List Key) : Prop where
  fresh : unique ks
  waiting : ∀ k, k ∈ ks → found e k = some ⟨none,false⟩

inductive Declare (g : Goal) : Env → List Key → Env → Prop where
  | done : Declare g e [] e
  | more : e.declare g k .constant = some f → Declare g f ks u → Declare g e (k::ks) u

variable {ks : List Key} {k q : Key} {e f : Env} {v : Objects.Value}

theorem declare (g : Goal) (different : unique ks) (empty : vacant e ks) :
    ∃ f, Declare g e ks f ∧ Pending f ks ∧ stays e f ∧ f.target = e.target := by
  induction ks generalizing e with
  | nil => exact ⟨e,.done,⟨rfl,fun _ h => nomatch h⟩,fun _ _ h => h,rfl⟩
  | cons k ks ih =>
    obtain ⟨notin,rest⟩ := Bool.and_eq_true_iff.mp different
    have sep : k ∉ ks := of_decide_eq_true notin
    have free := empty k List.mem_cons_self
    let a := e.push k ⟨none,false⟩
    have first : e.declare g k .constant = some a := by
      unfold found at free
      simp only [Env.declare,free]
      cases g <;> rfl
    have more : vacant a ks := by
      intro j hj
      have ne : k ≠ j := fun eq => sep (eq.symm ▸ hj)
      change TopLevel.find j ((k,_)::e.locals) = none
      rw [TopLevel.find_other _ ne]
      exact empty j (List.mem_cons_of_mem _ hj)
    obtain ⟨f,tail,pending,same,target⟩ := ih rest more
    refine ⟨f,.more first tail,⟨different,?_⟩,?_,target⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | present
      · exact same _ _ (TopLevel.find_head _ _ _)
      · exact pending.waiting j present
    · intro j c hc
      have ne : k ≠ j := by
        intro eq
        subst j
        rw [free] at hc
        contradiction
      apply same
      exact (TopLevel.find_other _ ne _).trans hc

theorem bound.read (g : Goal) (b : bound e k v) :
    e.read g k = some v ∧ ∀ x, e.assign g k x = none := by
  unfold bound found at b
  constructor
  · simp only [Env.read,b]
  · intro x
    simp only [Env.assign,b]

structure Initialized (g : Goal) (e : Env) (k : Key) (v : Objects.Value) (f : Env) : Prop where
  tdz : e.read g k = none
  init : e.initialize k v = some f
  now : bound f k v
  keeps : ∀ {q x}, bound e q x → bound f q x
  target : f.target = e.target

theorem Pending.start (g : Goal) (p : Pending e (k::ks)) (v : Objects.Value) :
    ∃ f, Initialized g e k v f ∧ Pending f ks := by
  have wait := p.waiting k List.mem_cons_self
  obtain ⟨sep,more⟩ := Bool.and_eq_true_iff.mp p.fresh
  have fresh : k ∉ ks := of_decide_eq_true sep
  let f := e.push k ⟨some v,false⟩
  refine ⟨f,⟨?_,?_,TopLevel.find_head _ _ _,?_,rfl⟩,more,?_⟩
  · unfold found at wait
    simp only [Env.read,wait]
  · unfold found at wait
    rw [Env.initialize,wait]
    rfl
  · intro q x b
    have ne : k ≠ q := by
      intro eq
      subst q
      unfold bound at b
      rw [wait] at b
      cases b
    exact (TopLevel.find_other _ ne _).trans b
  · intro q h
    have ne : k ≠ q := fun eq => fresh (eq.symm ▸ h)
    exact (TopLevel.find_other _ ne _).trans (p.waiting q (List.mem_cons_of_mem _ h))

end JsProof.Test262.TemporalDay
