import ObjectStringReplaceLoop

/-! The callbacks advance through exactly a prefix of the planned
indices. After an abrupt completion, every earlier return was converted
successfully. The terminal heap is the one left by the failing step. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Functional
open Values (Text)
open Replacement (Mode positions Matches)
variable {S : Type}

inductive Prior (ops : Ops S) (j : Job) : Heap S → List Nat → Heap S → Prop
  | nil : Prior ops j h [] h
  | step : Applied ops j h i (.normal text,t) →
      Prior ops j t rest u → Prior ops j h (i :: rest) u

def Abrupt : Completion Text → Prop
  | .normal _ => False
  | _ => True

variable {ops : Ops S} {j : Job} {h : Heap S} {pre : Text}
  {cursor : Nat} {is : List Nat} {out : Trace S}

theorem Built.normal (ok : Built ops j h pre cursor is out) (normal : out.result = .normal text) :
    out.attempted = is ∧ Prior ops j h is out.heap ∧ Text.Representable text := by
  induction ok with
  | done valid => cases normal;exact ⟨rfl,.nil,valid⟩
  | invalid | thrown => cases normal
  | step applied _ _ ih =>
    obtain ⟨same,past,good⟩ := ih normal
    exact ⟨congrArg (List.cons _) same,.step applied past,good⟩

theorem Built.abrupt (ok : Built ops j h pre cursor is out) (raised : Abrupt out.result) :
    ∃ earlier i later t, is = earlier ++ i :: later ∧
      out.attempted = earlier ++ [i] ∧ Prior ops j h earlier t ∧
      Applied ops j t i (out.result,out.heap) := by
  induction ok with
  | done => cases raised
  | invalid applied | thrown applied => exact ⟨[],_,_,_,rfl,rfl,.nil,applied⟩
  | step applied _ _ ih =>
    obtain ⟨before,i,after,t,all,tried,past,failed⟩ := ih raised
    exact ⟨_ :: before,i,after,t,congrArg (List.cons _) all,
      congrArg (List.cons _) tried,.step applied past,failed⟩

theorem Built.prefix (ok : Built ops j h pre cursor is out) :
    ∃ rest, is = out.attempted ++ rest := by
  induction ok with
  | done => exact ⟨[],rfl⟩
  | invalid | thrown => exact ⟨_,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨rest,eq⟩ := ih
    exact ⟨rest,congrArg (List.cons _) eq⟩

def run (ops : Ops S) (m : Mode) (j : Job) (h : Heap S) :=
  if ops.conversion.callable h j.fn && allowed j.subject && allowed j.search
  then build ops j h [] 0 (positions m j.subject j.search) else none

structure Executed (ops : Ops S) (m : Mode) (j : Job) (h : Heap S) (out : Trace S) : Prop where
  callable : ops.conversion.callable h j.fn = true
  subject : Text.Representable j.subject
  search : Text.Representable j.search
  effects : ∃ is, Matches j.subject j.search m 0 is ∧ Built ops j h [] 0 is out

theorem run_iff : run ops m j h = some out ↔ Executed ops m j h out := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next valid =>
      rw [Bool.and_eq_true,Bool.and_eq_true,allowed_iff,allowed_iff] at valid
      exact ⟨valid.1.1,valid.1.2,valid.2,_,Replacement.correct ..,built ok⟩
    next => cases ok
  · intro proof
    obtain ⟨fn,subject,search,is,sites,done⟩ := proof
    rw [run,fn,allowed_iff.mpr subject,allowed_iff.mpr search,
      Replacement.positions_iff.mpr sites]
    exact done.exact

theorem Executed.unique (p : Executed ops m j h out) (q : Executed ops m j h other) :
    out = other := Option.some.inj ((run_iff.mpr p).symm.trans (run_iff.mpr q))

theorem Executed.complete (p : Executed ops m j h out) (normal : out.result = .normal text) :
    Matches j.subject j.search m 0 out.attempted ∧
    Prior ops j h out.attempted out.heap ∧ Text.Representable text := by
  obtain ⟨_,sites,done⟩ := p.effects
  obtain ⟨eq,past,valid⟩ := done.normal normal
  rw [eq]; exact ⟨sites,past,valid⟩

theorem Executed.failed (p : Executed ops m j h out) (raised : Abrupt out.result) :
    ∃ earlier i later t, Matches j.subject j.search m 0 (earlier ++ i :: later) ∧
      out.attempted = earlier ++ [i] ∧ Prior ops j h earlier t ∧
      Applied ops j t i (out.result,out.heap) := by
  obtain ⟨_,sites,done⟩ := p.effects
  obtain ⟨earlier,i,later,t,rfl,tried,past,failed⟩ := done.abrupt raised
  exact ⟨earlier,i,later,t,sites,tried,past,failed⟩

theorem Executed.skip (p : Executed ops m j h out)
    (miss : ∀ i, ¬ Occurrence.At j.subject j.search i) :
    out.result = .normal j.subject ∧ out.heap = h ∧ out.attempted = [] := by
  obtain ⟨_,sites,done⟩ := p.effects
  cases sites.unique (.done (fun i _ => miss i))
  cases done with
  | done => exact ⟨rfl,rfl,rfl⟩

theorem Executed.gaps (p : Executed ops .all j h out) (normal : out.result = .normal text)
    (empty : j.search = []) : out.attempted.length = j.subject.length + 1 := by
  have sites := (p.complete normal).1
  rw [empty] at sites
  exact sites.gaps

end JsProof.Objects.Strings.Functional
