import FlowLexicalDynamicScripts
import Test262LexicalDynamicLaws

/-!
The live observation and final frame agree with the source interpreter
on all seven program forms, including rejected modes. The public
postcondition concerns exactly the modes admitted by the parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}
open LexicalDynamic (Generated callable)
open ReturnFlowComposition (invoke invoke_eq)
variable {fn : Generated} {answer : Except V V}
open LexicalDynamic (Mode Observation family required allowed)
variable {p : LexicalDynamic.Program} {r : Observation} {mode : Mode}


theorem run_eq (caller : Bool) (p : LexicalDynamic.Program) :
    effect (run caller p) realm = (LexicalDynamic.run caller p).map pair := by
  cases p with
  | indirect a =>
    rw [run,LexicalDynamic.run,← alias_eq]
    exact prepared (expression_eq _ _)
  | caught x =>
    rw [run,LexicalDynamic.run,← alias_eq]
    exact prepared (caught_eq _ _)
  | createdOnly x =>
    rw [run,sequence,make_eq,LexicalDynamic.run]
    cases LexicalDynamic.make caller ⟨false,.bare x⟩ <;> rfl
  | called x n =>
    rw [run,sequence,make_eq,LexicalDynamic.run]
    cases LexicalDynamic.make caller ⟨false,.assign x n⟩ with
    | none => rfl
    | some f =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [← install_eq]
      exact prepared (fun g => call_eq _ g (generated_eq _))
  | direct =>
    rw [run,LexicalDynamic.run,← install_eq]
    exact prepared (fun g => call_eq _ g (direct_eq _ _))
  | hoisted x =>
    rw [run,LexicalDynamic.run]
    cases caller with
    | true => rfl
    | false =>
      rw [insist,ite_eq_left (show (!false) = true from rfl),sequence,store_effect,bindVar_eq]
      unfold realm
      cases LexicalDynamic.bindVar ⟨freshRealm,none⟩ x false <;> rfl
  | ordinary =>
    rw [run,LexicalDynamic.run]
    cases caller with
    | true => rfl
    | false =>
      rw [insist,ite_eq_left (show (!false) = true from rfl),prepare_eq,install_eq]
      cases LexicalDynamic.install "f" created <;> rfl

theorem run_iff : Trace (run caller p) realm r t ↔
    LexicalDynamic.run caller p = some r ∧ r.state = t := by
  rw [Trace,trace_iff,run_eq]
  cases LexicalDynamic.run caller p with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some actual =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq,pair,Prod.mk.injEq]
    exact and_congr_right fun h => by cases h; rfl

def Accepted (caller : Bool) (p : LexicalDynamic.Program) :=
  Trace (run caller p) realm (required p) (required p).state

theorem accepted_iff :
    Accepted caller p ↔ LexicalDynamic.run caller p = some (required p) :=
  run_iff.trans (and_iff_left rfl)

def Observed (p : LexicalDynamic.Program) :=
  ∀ strict, allowed (family p) strict = true → Accepted strict p

theorem observed_iff : Observed p ↔ LexicalDynamic.Observed p :=
  forall_congr' fun _ => imp_congr Iff.rfl accepted_iff

theorem all_modes (p : LexicalDynamic.Program) : Observed p :=
  observed_iff.mpr (LexicalDynamic.complete p)

theorem indirect (caller : Bool) (a : Statement) :
    ∃ result, Trace (run caller (.indirect a)) realm result result.state ∧
      result.state.global.own (key "s") = some (.data intrinsic true true false) ∧
      result.value = LexicalDynamic.imported a := by
  obtain ⟨result,hit,rest⟩ := LexicalDynamic.alias_preserved caller a
  exact ⟨result,run_iff.mpr ⟨hit,rfl⟩,rest⟩

end JsProof.Test262.LexicalDynamicComposition
