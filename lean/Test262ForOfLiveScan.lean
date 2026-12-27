import Test262ForOfLiveData

/-!
A pull rereads its current collection. Forward progress is by physical
slot for keyed data and by dense index for arrays. Each successful
assertion observes the item before the shift and body mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
open JsProof.Objects

inductive Scan where
  | done
  | item (sample : Sample) (next : Nat)
  deriving Lean.ToExpr

def project (paired : Bool) : Keyed.Scan → Scan
  | .done => .done
  | .yield e j => .item (if paired then .pair e.key e.value else .one e.key) j

def pull : Collection → Nat → Scan
  | .array xs,i =>
    match xs.drop i with
    | [] => .done
    | x::_ => .item (.one x) (i+1)
  | .keyed paired xs,i => project paired (Keyed.advance xs (.openAt i))

inductive Pull : Collection → Nat → Scan → Prop
  | endOf {xs : List Atom} : xs.drop i = [] → Pull (.array xs) i .done
  | index {xs : List Atom} : xs.drop i = x::tail → Pull (.array xs) i (.item (.one x) (i+1))
  | keys : Keyed.Advanced xs (.openAt i) r → Pull (.keyed paired xs) i (project paired r)

theorem pull_iff {c i o} : pull c i = o ↔ Pull c i o := by
  constructor
  · intro h
    subst o
    cases c with
    | array xs =>
      cases hd : xs.drop i with
      | nil => rw [pull,hd]; exact .endOf hd
      | cons x tail => rw [pull,hd]; exact .index hd
    | keyed => exact .keys (Keyed.advance_iff.mp rfl)
  · intro h
    cases h with
    | index hd | endOf hd => rw [pull,hd]
    | keys next => rw [pull,Keyed.advance_iff.mpr next]

/-- Done depends on the current suffix, including deletion marks. -/
theorem exhausted_keys {paired xs i} :
    Pull (.keyed paired xs) i .done ↔ Keyed.elements (xs.drop i) = [] := by
  constructor
  · intro h
    have eq := pull_iff.mpr h
    rw [pull] at eq
    cases hs : Keyed.advance xs (.openAt i) with
    | done =>
      cases Keyed.advance_iff.mp hs with
      | endOf empty => exact empty
    | yield => rw [hs] at eq; cases eq
  · intro empty
    exact .keys (r := .done) (.endOf empty)

/-- Matching entries past a deletion do not reuse its position. -/
theorem gap {paired} {xs : Keyed.Table} {i e n} (first : Keyed.First (xs.drop i) e n) :
    Pull (.keyed paired xs) i (.item (if paired then .pair e.key e.value else .one e.key)
      (i+(n+1))) :=
  .keys (.live first)

inductive Goal where
  | direct (value : Sample)
  | queue (pending : List Sample)
  deriving Lean.ToExpr

def Goal.current : Goal → Option Sample
  | .direct v => some v
  | .queue xs => xs.head?

/-- After each shift the last variable receives null. A subsequent
read of null[0] is outside this successful-execution profile. -/
def Goal.next : Goal → Goal
  | .direct v => .direct v
  | .queue xs => .queue xs.tail

def Goal.nonNull (g : Goal) : Bool :=
  match g.current with
  | none | some (.one (.primitive .null)) => false
  | some _ => true

structure Body where
  guarded : Bool
  changes : List Edit
  deriving Lean.ToExpr

def Body.edits (b : Body) (after : Goal) :=
  if b.guarded && !after.nonNull then [] else b.changes

structure State where
  data : Collection
  cursor : Nat
  expected : Goal
  count : Nat
  deriving Lean.ToExpr

def State.resume (s : State) (j : Nat) (d : Collection) : State :=
  ⟨d,j,s.expected.next,s.count+1⟩

inductive Iterated (b : Body) : State → List Sample → State → Prop
  | stop {s : State} : Pull s.data s.cursor .done → Iterated b s [] s
  | more {s : State} : Pull s.data s.cursor (.item x j) → s.expected.current = some x →
      Edited s.data (b.edits s.expected.next) d → Iterated b (s.resume j d) xs t →
      Iterated b s (x::xs) t

theorem Iterated.effects {b s xs t} (h : Iterated b s xs t) (ok : s.data.Valid) :
    t.count = s.count + xs.length ∧ t.data.Valid ∧ t.data.kind = s.data.kind ∧
      Pull t.data t.cursor .done := by
  induction h with
  | stop last => exact ⟨rfl,ok,rfl,last⟩
  | more _ _ changed _ ih =>
    obtain ⟨vd,kd⟩ := changed.preserves ok
    obtain ⟨count,vt,kt,last⟩ := ih vd
    refine ⟨?_,vt,kt.trans kd,last⟩
    rw [count,List.length_cons]
    simp only [State.resume,Nat.add_assoc,Nat.add_comm 1]

end JsProof.Test262.ForOf.Live
