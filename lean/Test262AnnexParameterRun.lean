import Test262AnnexParameterEffects

/-!
A returning wrapper discards its own parameter and lexical environments before checking the global snapshots. A separate callback must really throw ReferenceError for f in the writable case. All direct or captured assertions must agree with the values predicted by the environment structure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

def verify (name : String) (expected : Literal) (s : State) : Option State := do
  assertValue s (← AnnexEval.own s.globals name) expected.value

def Program.extra (p : Program) := AnnexBarrier.eligible p.origin.path .f

def Program.count (p : Program) := if p.extra then 3 else 2

def finish (p : Program) (s : State) : Option State := do
  match p.origin.home with
  | .global => pure s
  | .caller =>
    let t ← verify "init" p.first {s with locals := {}}
    let u ← verify p.origin.slot p.second t
    if p.extra then AnnexBarrier.inspect .global u .referenceError else pure u

def End (p : Program) (v z : State) :=
  match p.origin.home with
  | .global => z = v
  | .caller =>
    let released := {v with locals := {}}
    let checked := {released with checked := released.checked + 2}
    AnnexEval.own released.globals "init" = some p.first.value ∧
    AnnexEval.own released.globals p.origin.slot = some p.second.value ∧
    (if p.extra then
       AnnexBarrier.Resolves .global checked .value .referenceError ∧
       z = {checked with checked := checked.checked+1}
     else z = checked)

theorem verify_iff : verify name e s = some t ↔
    AnnexEval.own s.globals name = some e.value ∧ t = {s with checked := s.checked+1} := by
  constructor
  · intro ok
    obtain ⟨_,read,checked⟩ := unpack ok
    obtain ⟨rfl,rfl⟩ := asserted_iff.mp checked
    exact ⟨read,rfl⟩
  · rintro ⟨read,rfl⟩
    exact repack read (asserted_iff.mpr ⟨rfl,rfl⟩)

theorem finish_iff : finish p v = some z ↔ End p v z := by
  rw [finish,End]
  cases p.origin.home with
  | global => exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  | caller =>
    constructor
    · intro ok
      obtain ⟨_,a,ok⟩ := unpack ok
      obtain ⟨read,rfl⟩ := verify_iff.mp a
      obtain ⟨_,b,ok⟩ := unpack ok
      obtain ⟨other,rfl⟩ := verify_iff.mp b
      refine ⟨read,other,?_⟩
      split at ok
      next yes =>
        rw [ite_eq_left yes]
        obtain ⟨err,rfl⟩ := AnnexBarrier.inspect_iff.mp ok
        cases err with
        | throws ref => exact ⟨ref,rfl⟩
      next no =>
        rw [ite_eq_right no]
        exact (Option.some.inj ok).symm
    · rintro ⟨a,b,last⟩
      refine repack (verify_iff.mpr ⟨a,rfl⟩) (repack (verify_iff.mpr ⟨b,rfl⟩) ?_)
      split at last
      next yes => rw [ite_eq_left yes];exact AnnexBarrier.inspect_iff.mpr ⟨.throws last.1,last.2⟩
      next no => rw [ite_eq_right no];exact congrArg some last.symm

def run (p : Program) : Option State := do
  let s ← seed p.origin
  let t ← prepare p.origin.home p.origin.path p.block.form s
  let u ← sample p.origin "init" p.first t
  let v ← between p u
  finish p v

def Runs (p : Program) (z : State) := ∃ s t u v, Flow p s t u v ∧ End p v z

theorem run_iff : run p = some z ↔ Runs p z := by
  constructor
  · intro yes
    obtain ⟨_,seeded,yes⟩ := unpack yes
    obtain ⟨_,setup,yes⟩ := unpack yes
    obtain ⟨_,first,yes⟩ := unpack yes
    obtain ⟨_,inside,done⟩ := unpack yes
    exact ⟨_,_,_,_,⟨seeded,prepare_iff.mp setup,sample_iff.mp first,between_iff.mp inside⟩,
      finish_iff.mp done⟩
  · rintro ⟨_,_,_,_,flow,last⟩
    exact repack flow.start (repack (prepare_iff.mpr flow.setup) (repack
      (sample_iff.mpr flow.before) (repack (between_iff.mpr flow.rest) (finish_iff.mpr last))))

theorem Runs.unique (left : Runs p z) (right : Runs p w) : z = w :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem Runs.correct (ok : Runs p z) :
    p.origin.first = p.first.value ∧ p.origin.second = p.second.value ∧
    z.checked = p.count ∧ z.globals.own (key "f") = none ∧
    (p.origin.home = .caller →
      Slot z "init" p.origin.first ∧ Slot z p.origin.slot p.origin.second ∧ z.locals = {}) := by
  obtain ⟨_,_,_,v,done,post⟩ := ok
  unfold End at post
  cases h : p.origin.home with
  | global =>
    rw [h] at post
    subst z
    obtain ⟨left,right,count,clean⟩ := done.direct h
    have total : p.count = 2 := by
      unfold Program.count Program.extra
      cases e : p.origin <;> rw [e] at h <;> first | rfl | cases h
    exact ⟨left,right,count.trans total.symm,clean,fun h => nomatch h⟩
  | caller =>
    rw [h] at post
    obtain ⟨a,b,count,clean⟩ := done.recorded h
    obtain ⟨left,right,last⟩ := post
    refine ⟨Option.some.inj (a.read.symm.trans left),Option.some.inj (b.read.symm.trans right),?_⟩
    unfold Program.count
    split at last
    next yes =>
      rw [ite_eq_left yes,last.2]
      exact ⟨by dsimp only;rw [count],clean,fun _ => ⟨a,b,rfl⟩⟩
    next no =>
      rw [ite_eq_right no,last]
      exact ⟨by dsimp only;rw [count],clean,fun _ => ⟨a,b,rfl⟩⟩

end JsProof.Test262.AnnexParameter
