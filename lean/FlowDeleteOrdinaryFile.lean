import FlowDeleteOrdinary
import FlowRun

/-!
Each assertion observes the heap that survived deletion and any store
of its result. Compiling the observations separately permits concatenating
two batches over the same post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Ordinary
open Objects DeleteOrdinary
open ObjectBox (World)
open Flow.ObjectEffect (inspect inspect_iff)
open GeneratorMeta (V)

def check (strict : Bool) : List (Query × V) → Code Unit
  | [] => .done ()
  | (q,v)::rest =>
    (inspect fun h => decide (q.readValue strict h = some v)).bind fun _ => check strict rest

variable {strict : Bool} {h t u : World} {p : DeleteOrdinary.Program} {xs : List (Query × V)}

theorem checks_iff :
    Flow.Runs (Flow.plain expand) (check strict xs) h () t ↔
      checks strict h xs = true ∧ h = t := by
  induction xs generalizing h with
  | nil =>
    rw [check,Flow.Runs.done_iff]
    exact ⟨fun ok => ⟨rfl,ok.2⟩,fun ok => ⟨rfl,ok.2⟩⟩
  | cons head tail ih =>
    obtain ⟨q,v⟩ := head
    rw [check,Flow.Runs.bind_iff,checks,List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨⟩,_,first,rest⟩
      obtain ⟨seen,rfl⟩ := inspect_iff.mp first
      obtain ⟨more,same⟩ := ih.mp rest
      exact ⟨⟨seen,more⟩,same⟩
    · rintro ⟨⟨seen,more⟩,rfl⟩
      exact ⟨(),_,inspect_iff.mpr ⟨seen,rfl⟩,ih.mpr ⟨more,rfl⟩⟩

def program (strict : Bool) (p : DeleteOrdinary.Program) : Code Unit :=
  (place strict p.ref p.placement).bind fun _ => check strict p.checks

def Evaluates (strict : Bool) (p : DeleteOrdinary.Program) (h t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program strict p) h) (Flow.VM.start (.done ()) t)

theorem evaluates_iff :
    Evaluates strict p h t ↔
      p.placement.Observed strict p.ref h t ∧ checks strict t p.checks = true := by
  rw [Evaluates,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,placed,checked⟩
    obtain ⟨ok,rfl⟩ := checks_iff.mp checked
    exact ⟨placed_iff.mp placed,ok⟩
  · rintro ⟨placed,checked⟩
    exact ⟨(),_,placed_iff.mpr placed,checks_iff.mpr ⟨checked,rfl⟩⟩

theorem unique (a : Evaluates strict p h t) (b : Evaluates strict p h u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def Accepted (strict : Bool) (p : DeleteOrdinary.Program) (t : World) : Prop :=
  ∃ h, Prepared strict p h ∧ Evaluates strict p h t

theorem accepted_iff : Accepted strict p t ↔ Passed strict p t := by
  constructor
  · rintro ⟨_,setup,ran⟩; exact ⟨_,setup,evaluates_iff.mp ran⟩
  · rintro ⟨_,setup,ran⟩; exact ⟨_,setup,evaluates_iff.mpr ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts program h, LexedWith DeleteOrdinary.lexAll strict src ts ∧
    DeleteOrdinary.parse ts = some program ∧ Accepted strict program h

theorem pass_iff {src} : Pass strict src ↔ DeleteOrdinary.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.DeleteComposition.Ordinary
