import FlowClassPrivateExercise
import Test262ClassPrivateMembers
import FlowSeries
import FlowRun

/-! Select the public check method before its observations. The same
    closure returns after the private operation, in the updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateMembers.MemberFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V)
open Flow (Runs)
open Classes (Address)

variable {h t u : World} {p : Program} {a : Address} {strict : Bool}

def check (i : ObjectId) (test : Assertion) : ProgramStep Unit :=
  publicRead i name test.op (.primitive test.expected)

def checks (i : ObjectId) := Flow.Series.compile (check i)

theorem checks_iff (i tests) : Claim (checks i tests) (fun h => Verified h i tests) := by
  intro h t
  induction tests generalizing h with
  | nil =>
    rw [checks,Flow.Series.empty]
    exact ⟨fun eq => ⟨.done,eq⟩,fun ok => ok.2⟩
  | cons test tests ih =>
    rw [checks,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,rest⟩
      obtain ⟨seen,rfl⟩ := (public_iff ..).mp one
      obtain ⟨more,rfl⟩ := ih.mp rest
      exact ⟨.next seen more,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | next seen more => exact ⟨_,(public_iff ..).mpr ⟨seen,rfl⟩,ih.mpr ⟨more,rfl⟩⟩

def Evaluates (op : ProgramStep Unit) (s t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start op s) (Flow.VM.start (.done ()) t)

theorem append_checks {i xs ys} :
    Evaluates (checks i (xs ++ ys)) h t ↔
      ∃ mid, Evaluates (checks i xs) h mid ∧ Evaluates (checks i ys) mid t :=
  Flow.Series.trace_append

theorem finish_call {fn} (entry : Installed p a h)
    (selected : Classes.publicMethod h a.receiver p.member.checkName = some fn)
    (did : Performed p.member h a p.argument p.expected t) :
    Runs machine (ask (send 4 fn a.receiver .undef) p.result) t () u ↔
      p.returned = p.result ∧ t = u := by
  rw [← finish_iff entry did,finish,selected]
  change _ ↔ ClassPrivateMembers.ask _ _ = _
  rw [ask_iff,ClassPrivateMembers.ask_iff]
  exact calls 4 _ _ _

def compile (p : Program) : ProgramStep Unit :=
  (enter p).bind fun a =>
  fetch (fun h => Classes.publicMethod h a.receiver p.member.checkName) fun fn =>
  (checks a.receiver p.checks).bind fun _ =>
  (exercise p.member a p.argument p.expected).bind fun _ =>
  ask (send 4 fn a.receiver .undef) p.result

def Execution (p : Program) (t : World) := Evaluates (compile p) Classes.empty t

theorem execution_iff : Execution p t ↔ Passed strict p t := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,start,more⟩
    have entry := enter_iff.mp start
    obtain ⟨_,selected,rest⟩ := fetch_iff.mp more
    obtain ⟨tests,tail⟩ := (claim_bind (checks_iff _ _)).mp rest
    obtain ⟨⟨⟩,_,exercised,last⟩ := Runs.bind_iff.mp tail
    have did := (exercise_iff entry).mp exercised
    obtain ⟨matchResult,rfl⟩ := (finish_call entry selected did).mp last
    exact ⟨a,_,entry,tests,did,matchResult⟩
  · rintro ⟨a,h,entry,tests,did,same⟩
    have existsFn : ∃ fn, Classes.publicMethod h a.receiver p.member.checkName = some fn := by
      obtain ⟨_,_,_,_,_,_,_,found,_⟩ := entry
      exact ⟨_,found⟩
    obtain ⟨_,selected⟩ := existsFn
    exact ⟨a,_,enter_iff.mpr entry,fetch_iff.mpr ⟨_,selected,
      (claim_bind (checks_iff _ _)).mpr ⟨tests,Runs.bind_iff.mpr
        ⟨(),_,(exercise_iff entry).mpr did,(finish_call entry selected did).mpr ⟨same,rfl⟩⟩⟩⟩⟩

theorem unique (one : Execution p t) (two : Execution p u) : t = u :=
  ((Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)).2

theorem retained (ran : Execution p t) :
    ∃ a h fn, Installed p a h ∧ Classes.findSlot t a = some (p.member.slot fn) :=
  ((execution_iff (strict := false)).mp ran).retained

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution p h

theorem pass_iff {effective} : Pass strict effective ↔ ClassPrivateMembers.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ran⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mpr ok⟩

end JsProof.Test262.ClassPrivateMembers.MemberFlow
