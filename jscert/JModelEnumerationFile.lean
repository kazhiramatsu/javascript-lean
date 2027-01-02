import JModelEnumerationCall
import JModelReadProgram
import FlowSeries

/-!
A positive source contains a real enumeration. The prefix can install
getters or edit descriptors. After each query the suffix receives the
post-query store, including allocations and caught-error observations.
-/
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Enumeration
open Test262 Test262.Enumerate
open GeneratorMeta (V)
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {h t z : World} {q : Query} {g : Goal}

variable {c : Command} {xs ys : List Command} {strict : Bool} {src : String}

def statement : Command → Code World Unit
  | .request queryAst goal => query queryAst goal
  | other => AsyncMachine.modify fun s => step s other

theorem statement_iff :
    Ends (statement c) h () t ↔ Enumerate.Step h c t := by
  cases c with
  | request => exact query_iff
  | _ => exact AsyncMachine.modify_iff.trans step_iff

def block : List Command → Code World Unit := Flow.Series.compile statement

theorem cons : Ends (block (c::xs)) h () t ↔
    ∃ u, Ends (statement c) h () u ∧ Ends (block xs) u () t := by
  rw [AsyncMachine.relation,block,Flow.Series.cons]
  exact exists_congr fun _ => and_congr AsyncMachine.relation.symm AsyncMachine.relation.symm

theorem block_iff : Ends (block xs) h () t ↔ Ran h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [AsyncMachine.relation,block,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun run => by cases run; rfl⟩
  | cons x rest ih =>
    rw [cons]
    constructor
    · rintro ⟨_,first,tail⟩
      exact .next (statement_iff.mp first) (ih.mp tail)
    · intro run
      cases run with
      | next first tail => exact ⟨_,statement_iff.mpr first,ih.mpr tail⟩

theorem at_query : Ends (block (xs ++ .request q g :: ys)) h () z ↔
    ∃ u t, Ends (block xs) h () u ∧ Ends (query q g) u () t ∧ Ends (block ys) t () z := by
  constructor
  · intro run
    obtain ⟨u,left,tail⟩ := Flow.Series.trace_append.mp run
    obtain ⟨t,step,right⟩ := cons.mp tail
    exact ⟨u,t,left,step,right⟩
  · rintro ⟨u,t,left,step,right⟩
    exact Flow.Series.trace_append.mpr ⟨u,left,cons.mpr ⟨t,step,right⟩⟩

def Observed (xs : List Command) :=
  ∃ before after q g, xs = before ++ .request q g :: after

theorem observed_iff : Observed xs ↔ xs.any Command.observes = true := by
  constructor
  · rintro ⟨left,right,q,g,rfl⟩
    induction left with
    | nil => rfl
    | cons x rest ih =>
      rw [List.cons_append,List.any_cons,ih,Bool.or_true]
  · induction xs with
    | nil => intro bad; cases bad
    | cons x rest ih =>
      rw [List.any_cons,Bool.or_eq_true]
      rintro (ok | tail)
      · cases x <;> try cases ok
        exact ⟨[],rest,_,_,rfl⟩
      · obtain ⟨left,right,q,g,eq⟩ := ih tail
        exact ⟨x::left,right,q,g,congrArg (List.cons x) eq⟩

def Session (p : Enumerate.Program) := block p.commands

def ResultOf (p : Enumerate.Program) (_ : Unit) (last : World) :=
  ∃ left right q g u t v start out, p.commands = left ++ .request q g :: right ∧
    Ends (block left) initial () u ∧ prepare u q g = some (v,start) ∧
    Seen start q v out ∧ finish (report q v start out) g out.result = some t ∧
    Ends (block right) t () last

theorem completes {p : Enumerate.Program} :
    p.Success ↔ ∃ last, Ends (Session p) initial () last ∧ ResultOf p () last := by
  constructor
  · rintro ⟨observed,last,run⟩
    have done := block_iff.mpr run
    refine ⟨last,done,?_⟩
    obtain ⟨left,right,q,g,eq⟩ := observed_iff.mpr observed
    rw [eq] at done
    obtain ⟨u,t,first,step,tail⟩ := at_query.mp done
    obtain ⟨v,start,out,ready,seen,finished⟩ := query_iff.mp step
    exact ⟨left,right,q,g,u,t,v,start,out,eq,first,ready,seen_iff.mpr seen,finished,tail⟩
  · rintro ⟨last,done,left,right,q,g,_,_,_,_,_,eq,_⟩
    exact ⟨observed_iff.mp ⟨left,right,q,g,eq⟩,last,block_iff.mp done⟩

def Script := ReadProgram.File lexAll parse Session initial ResultOf

theorem file : Enumerate.Pass strict src ↔ Script strict src := by
  rw [Script,ReadProgram.file_iff,Enumerate.Pass]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [completes]
  exact ⟨fun run => ⟨(),run⟩,fun ⟨⟨⟩,run⟩ => run⟩

end JsProof.JSCert.Registered.Enumeration
