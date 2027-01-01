import FlowMetadataSteps

/-!
Function metadata files have exactly the same successful executions in
the original relation, the executable checker and the shared stack
machine. Adjacent command sequences share their entire boundary state.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadataComposition
open Values Objects FunctionMetadata
open Classes (Memory)

def compile : List Command → Code Unit
  | [] => .done ()
  | c::cs => .request c fun _ => compile cs

def Evaluates (call : Calls Memory) (s : State) (cs : List Command) (t : State) : Prop :=
  Flow.VM.Trace (lower call) (Flow.VM.start (compile cs) s) (Flow.VM.start (.done ()) t)

variable {call : Calls Memory} {s t u : State} {c : Command} {cs xs ys : List Command}

theorem sequence_iff :
    Flow.Runs (Flow.plain (lower call)) (compile cs) s () t ↔ Runs s cs t := by
  induction cs generalizing s with
  | nil =>
    rw [compile]
    exact ⟨fun h => (by cases h; exact .done), fun h => by cases h; exact .done⟩
  | cons c cs ih =>
    rw [compile,Flow.Runs.request_iff]
    constructor
    · rintro ⟨_,⟨⟩,_,first,rest⟩
      exact .next (step_iff.mp first) (ih.mp rest)
    · intro h
      cases h with
      | next first rest => exact ⟨trivial,(),_,step_iff.mpr first,ih.mpr rest⟩

theorem evaluates_iff : Evaluates call s cs t ↔ Runs s cs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem transition_iff : Transition s c t ↔ execute s c = some t := by
  refine ⟨?_,transition⟩
  intro ok
  cases ok with
  | declare ran => rw [execute,ran]; rfl
  | assign ran => rw [execute,ran]; rfl
  | compare seen ne =>
    rw [execute,seen,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [ite_eq_right ne]
    rfl
  | verify seen valid =>
    rw [execute,seen,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [inspect_iff.mpr valid]
    rfl

theorem series_iff : Evaluates call s cs t ↔ series s cs = some t := by
  rw [evaluates_iff]
  refine ⟨?_,runs⟩
  intro ok
  induction ok with
  | done => rfl
  | next head _ ih =>
    rw [series,transition_iff.mp head]
    exact ih

theorem unique {other : Calls Memory} (a : Evaluates call s cs t)
    (b : Evaluates other s cs u) : t = u :=
  Option.some.inj ((series_iff.mp a).symm.trans (series_iff.mp b))

theorem runs_append_iff : Runs s (xs ++ ys) t ↔
    ∃ u, Runs s xs u ∧ Runs u ys t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨_,.done,h⟩
    · rintro ⟨_,empty,rest⟩; cases empty; exact rest
  | cons c cs ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | next first tail =>
        obtain ⟨_,left,right⟩ := ih.mp tail
        exact ⟨_,.next first left,right⟩
    · rintro ⟨_,left,right⟩
      cases left with
      | next first tail => exact .next first (ih.mpr ⟨_,tail,right⟩)

theorem append_iff : Evaluates call s (xs ++ ys) t ↔
    ∃ u, Evaluates call s xs u ∧ Evaluates call u ys t := by
  rw [evaluates_iff,runs_append_iff]
  constructor
  · rintro ⟨_,a,b⟩; exact ⟨_,evaluates_iff.mpr a,evaluates_iff.mpr b⟩
  · rintro ⟨_,a,b⟩; exact ⟨_,evaluates_iff.mp a,evaluates_iff.mp b⟩

theorem observations (ran : Evaluates call s cs t) :
    t.events.length = s.events.length + count cs :=
  (evaluates_iff.mp ran).observations

def Success (p : FunctionMetadata.Program) : Prop :=
  p.observes = true ∧ ∃ t, ∀ call, Evaluates call {} p.commands t

theorem success_iff {p : FunctionMetadata.Program} : Success p ↔ p.Success := by
  constructor
  · rintro ⟨live,t,all⟩
    have run := all (fun _ _ _ h => (.typeError,h))
    exact ⟨live,t,evaluates_iff.mp run,(observations run).trans (Nat.zero_add _)⟩
  · rintro ⟨live,t,ran,_⟩
    exact ⟨live,t,fun _ => evaluates_iff.mpr ran⟩

theorem check_success_iff {p : FunctionMetadata.Program} : p.check = true ↔ Success p := by
  constructor
  · exact fun ok => success_iff.mpr (FunctionMetadata.Program.success ok)
  · rintro ⟨live,t,all⟩
    have run := all (fun _ _ _ h => (.typeError,h))
    rw [FunctionMetadata.Program.check,FunctionMetadata.Program.run,live,series_iff.mp run]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ FunctionMetadata.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩; exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩; exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.FunctionMetadataComposition
