import Test262FunctionNameMethodRead

/-! The same object layout and descriptor observations are used for
the ordinary result and the counterexample to renderer independence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

open RegExpReplacementRendering (compact grouped)

def Verified (p : Program) :=
  RegExpReplacementRendering.Pair FunctionNameProperty.original FunctionNameProperty.literal ∧
  ∀ r, Spells r → Executed r p.marks p.queries p.calls

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨FunctionNameProperty.choices,fun _ sp => executed sp ok⟩

def differs (m : Prefixes) (p : Plan) (q : Query) :=
  isRight compact m p q && !(isRight grouped m p q)

def signal (p : Program) :=
  match p.calls with
  | [] => false
  | first::_ => p.queries.any (differs p.marks first)

def Changed (m : Prefixes) (p : Plan) (q : Query) :=
  Observed compact m p q ∧ ResultAt grouped p q.item ∧ ¬ Observed grouped m p q

def Contrast (p : Program) :=
  ∃ plan q, plan ∈ p.calls ∧ q ∈ p.queries ∧ Changed p.marks plan q

theorem changed {m p qs} (ok : List.any qs (differs m p) = true) :
    ∃ q, q ∈ qs ∧ Changed m p q := by
  induction qs with
  | nil => cases ok
  | cons q qs ih =>
    cases result : differs m p q with
    | false =>
      rw [List.any_cons,result] at ok
      obtain ⟨q,found,diff⟩ := ih ok
      exact ⟨_,List.Mem.tail _ found,diff⟩
    | true =>
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp result
      obtain ⟨supported,_⟩ := Bool.and_eq_true_iff.mp yes
      refine ⟨_,List.Mem.head _,answered yes,resultAt _ _ (of_decide_eq_true supported),?_⟩
      intro bad
      have good : isRight grouped m p q = true :=
        Bool.and_eq_true_iff.mpr ⟨supported,decide_eq_true bad.2⟩
      rw [good] at no
      cases no

theorem contrasted {p} (ok : signal p = true) : Contrast p := by
  unfold signal at ok
  split at ok
  · cases ok
  next plan rest rows =>
    obtain ⟨q,found,diff⟩ := changed ok
    refine ⟨_,_,?_,found,diff⟩
    rw [rows]
    exact .head _

end JsProof.Test262.FunctionNameMethod
