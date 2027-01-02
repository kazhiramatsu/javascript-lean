import JModelClassSetProbe

/-!
Preserve the positive and negative joins in execution order. Individual
inputs have their own judgments but need not be tested during this run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ClassSetProbe
open Test262 ClassSets Flow.Linear RegExp.Sets
open AsyncMachine (Ends)
variable {p : Pattern} {want : Bool} {xs : List Input} {s t : Log}
  {program : ClassSets.Program} {strict : Bool} {src : String}

theorem loop :
    Ends (fallback p want xs) s () t ↔
      (∀ x ∈ xs, RegExp.Sets.test p x = want) ∧
      t = xs.foldl (fun prior x => (x,want)::prior) s := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro path
      have eq := (Flow.Runs.done_iff.mp (AsyncMachine.relation.mp path)).2
      exact ⟨fun _ h => (by cases h),eq.symm⟩
    · rintro ⟨_,rfl⟩
      exact Flow.VM.execution_iff.mpr .done
  | cons x rest ih =>
    rw [fallback,AsyncMachine.bind]
    constructor
    · rintro ⟨b,u,head,tail⟩
      obtain ⟨hit,rfl⟩ := probe_iff.mp head
      obtain ⟨same,run⟩ := AsyncMachine.checked.mp tail
      have eq : b = want := by cases b <;> cases want <;> first | rfl | cases same
      cases eq
      obtain ⟨all,done⟩ := ih.mp run
      refine ⟨?_,done⟩
      intro y member
      cases member with
      | head => exact hit
      | tail _ inner => exact all y inner
    · rintro ⟨all,done⟩
      have eq : (want == want) = true := by cases want <;> rfl
      exact ⟨want,_,probe_iff.mpr ⟨all x (.head _),rfl⟩,
        AsyncMachine.checked.mpr ⟨eq,ih.mpr ⟨fun y m => all y (.tail _ m),done⟩⟩⟩

def helper (q : ClassSets.Program) : Code Log Unit :=
  (batch q.regexp true q.yes).bind fun _ => batch q.regexp false q.no

def history (q : ClassSets.Program) (prior : Log) : Log :=
  (q.no.flatten,false)::(q.yes.flatten,!q.yes.isEmpty)::prior

theorem steps (pos : Batch program.regexp true program.yes)
    (neg : Batch program.regexp false program.no) :
    Ends (helper program) s () t ↔ t = history program s := by
  have ok : Ends (helper program) s () (history program s) := by
    apply AsyncMachine.bind.mpr
    refine ⟨(),_,call pos s,?_⟩
    exact call neg _
  exact ⟨fun tr => (AsyncMachine.unique tr ok).2,fun eq => eq.symm ▸ ok⟩

def Verified (p : ClassSets.Program) :=
  p.safe = true ∧ Batch p.regexp true p.yes ∧ Batch p.regexp false p.no ∧
  ∀ prior, Ends (helper p) prior () (history p prior)

theorem verified : Returns program ↔ Verified program := by
  constructor
  · intro h
    have yes := checks_iff.mp h.positive
    have no := checks_iff.mp h.negative
    exact ⟨h.safe,yes,no,fun _ => (steps yes no).mpr rfl⟩
  · rintro ⟨safe,pos,neg,_⟩
    exact ⟨safe,checks_iff.mpr pos,checks_iff.mpr neg⟩

def Script (strict : Bool) (src : String) :=
  ∃ head p, headerGrammar head = true ∧ src = script strict (head ++ ClassSets.Program.source p) ∧
    Verified p

theorem file : ClassSets.Pass strict src ↔ Script strict src := by
  constructor
  · rintro ⟨head,q,ok,text,run⟩
    exact ⟨head,q,(headerOK_eq head).symm.trans ok,text,verified.mp run⟩
  · rintro ⟨head,q,ok,text,run⟩
    exact ⟨head,q,(headerOK_eq head).trans ok,text,verified.mpr run⟩

end JsProof.JSCert.Registered.ClassSetProbe
