import JModelModuleOrderJobs

/-!
Read every capability from the terminal state, keeping the identity of
the unhandled report on the diagnostic arm. The report count, observed
labels, result array and success of the comparison are separate facts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OrderResults
open Test262 Test262.ModuleOrder

variable {ed : Edition} {p : ModuleOrder.Program} {ok : Bool} {t : World}

def ResultAt (t : World) (cap : Cap) (r : Async.Outcome) :=
  ∃ id, t.id cap = some id ∧ t.engine.lookup id = some (.settled r)

theorem result_iff {cap r} : ResultAt t cap r ↔ resultAt t cap r = true := by
  rw [ResultAt,resultAt]
  cases t.id cap with
  | none => exact ⟨fun ⟨_,h,_⟩ => (nomatch h),fun h => nomatch h⟩
  | some k =>
    have stored : (∃ id, some k = some id ∧ t.engine.lookup id = some (.settled r)) ↔
        t.engine.lookup k = some (.settled r) :=
      ⟨fun ⟨_,eq,h⟩ => (Option.some.inj eq).symm ▸ h,fun h => ⟨k,rfl,h⟩⟩
    rw [stored]
    dsimp only
    cases t.engine.lookup k with
    | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    | some value => cases value <;> simp

def Finals (t : World) (r : Async.Outcome) :=
  ResultAt t .execution r ∧ ResultAt t (.top .leaf) r ∧ ResultAt t (.top .parent) r ∧
  ResultAt t (.finalized .leaf) (published .leaf r) ∧
  ResultAt t (.finalized .parent) (published .parent r) ∧
  ResultAt t (.caught .leaf) (recovered (published .leaf r)) ∧
  ResultAt t (.caught .parent) (recovered (published .parent r)) ∧
  ResultAt t .starts (.fulfilled startedArray) ∧ ResultAt t .imports (.fulfilled importsArray)

theorem finals_iff : Finals t (completion p).result ↔ settled p t = true := by
  simp only [Finals,result_iff,settled,Bool.and_eq_true,and_assoc]

def Tracked (t : World) (ok : Bool) :=
  if ok then t.engine.unhandled = []
  else ∃ id, t.id .report = some id ∧ t.engine.unhandled = [id]

theorem tracked_iff : Tracked t ok ↔ unhandled t ok = true := by
  cases ok with
  | false =>
    simp only [Tracked,unhandled,Bool.false_eq_true,ite_false]
    cases t.id .report with
    | none => exact ⟨fun ⟨_,h,_⟩ => (nomatch h),fun h => nomatch h⟩
    | some id =>
      constructor
      · rintro ⟨_,eq,found⟩
        cases eq
        exact decide_eq_true found
      · intro h; exact ⟨id,rfl,of_decide_eq_true h⟩
  | true => simp [Tracked,unhandled]

def Seen (ed : Edition) (p : ModuleOrder.Program) (ok : Bool) (t : World) :=
  t.engine.queue = [] ∧ Finals t (completion p).result ∧
  t.requests = [p.leaf.request,p.parent.request] ∧ t.log = expectedLog ed p ∧
  decide (t.log = p.expected) = ok ∧ t.checks = [ok] ∧ t.reports = (if ok then 1 else 0) ∧
  ResultAt t .report (if ok then unitResult else .rejected (.testError 0)) ∧ Tracked t ok

theorem seen_iff : Seen ed p ok t ↔ Observed ed p ok t := by
  rw [Seen,finals_iff,result_iff,tracked_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩; exact ⟨a,b,c,d,e,f,g,h,i⟩
  · intro h; exact ⟨h.idle,h.outcomes,h.requests,h.log,h.agrees,h.once,h.reports,h.assertion,h.tracker⟩

theorem mismatch (bad : Seen ed p false t) :
    t.log ≠ p.expected ∧ t.reports = 0 ∧
    ∃ id, t.id .report = some id ∧ t.engine.lookup id = some (.settled (.rejected (.testError 0))) ∧
      t.engine.unhandled = [id] := by
  obtain ⟨h,n,id,binding,only⟩ := (seen_iff.mp bad).mismatch
  obtain ⟨i,a,r⟩ := result_iff.mpr (seen_iff.mp bad).assertion
  cases Option.some.inj (a.symm.trans binding)
  exact ⟨h,n,id,a,r,only⟩

end JsProof.JSCert.Registered.OrderResults
