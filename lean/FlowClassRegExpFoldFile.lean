import FlowClassRegExpFoldRows
import FlowClassRegExpFoldState

/-! Every accepted source has a replay with identical intermediate
    heaps. Preserving inactive slots never changes an assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpFold.FoldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open StringFlags (Realm Scope original)
open RegExpModifier (Source canEnter ctorName proto Query accessor Case initial)
open RegExpModifier.ModifierFlow (in_alphabet pattern_ascii extract valid_string valid_options
  scopeAfter property getter_effect accept)
open RegExpContext.ContextFlow (heapCell Plan)
open RegExpMatch.AccessFlow (check_effect)
open Values (Text Datum)
open RegExpFault (Input)
open RegExpSyntax (Chars)

theorem tested_again {scope p i h qs t} (brand : original scope i = some p.flags)
    (seen : Tested scope p i h qs t) : tests p i h qs = some t := by
  induction seen with
  | done => rfl
  | next read _ ih =>
    rw [tests,(result_iff brand).mpr read]
    exact ih

theorem replay {r cs t} (ran : Ran r cs t) (scope : Scope) :
    ∃ finalScope, Trace {r with scope := scope} cs ⟨t.heap,finalScope⟩ := by
  induction ran generalizing scope with
  | done => exact ⟨scope,trace_iff.mpr rfl⟩
  | @next r p i u h cs t c made seen _ ih =>
    obtain ⟨last,tail⟩ := ih (scopeAfter scope i c.source.x.code)
    refine ⟨last,trace_iff.mpr ?_⟩
    rw [execute,reconstruct made scope]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [tested_again made.flags seen]
    exact trace_iff.mp tail

def Complete (cs : Program) := ∃ t, Trace initial cs t

theorem complete_iff {cs} : Complete cs ↔ Verified cs := by
  refine ⟨fun ⟨_,run⟩ => ⟨_,executed (trace_iff.mp run)⟩,?_⟩
  rintro ⟨t,ran⟩
  obtain ⟨scope,hit⟩ := replay ran initial.scope
  exact ⟨⟨t.heap,scope⟩,hit⟩

theorem check_iff {cs} : Complete cs ↔ check cs = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨u,ran⟩
  rw [check,trace_iff.mp ran]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpFold.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpFold.FoldFlow
