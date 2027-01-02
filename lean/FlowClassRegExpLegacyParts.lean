import FlowClassRegExpLegacyFile
import Test262RegExpLegacyParts

/-! Checkpoint validity is conditional on recovering actual
    frame values. A missing checkpoint never witnesses successful execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

open RegExpLegacyParts (Delta checkpoint size Pending)
variable {p : Program} {ds : List Delta} {n : Nat}

theorem chunk_iff (fromHere : checkpoint p ds n = some x)
    (toThere : checkpoint p ds (n+1) = some y) :
    Trace p.name x ((p.rows.drop (n*size)).take size) y ↔ RegExpLegacyParts.Step p ds n := by
  rw [RegExpLegacyParts.Step,fromHere,toThere,result_iff]
  rfl

theorem pending_iff (here : checkpoint p ds n = some x) :
    Pending p ds n ↔ ∃ t, Trace p.name x (p.rows.drop (n*size)) t := by
  rw [Pending,here]
  change (run p.name x (p.rows.drop (n*size))).isSome = true ↔ _
  cases hit : run p.name x (p.rows.drop (n*size)) with
  | none =>
    constructor
    · intro no; cases no
    rintro ⟨t,ran⟩
    rw [result_iff,hit] at ran
    cases ran
  | some y => exact ⟨fun _ => ⟨y,result_iff.mpr hit⟩,fun _ => rfl⟩

theorem resume (fromHere : checkpoint p ds n = some x)
    (toThere : checkpoint p ds (n+1) = some y) (ok : RegExpLegacyParts.Step p ds n)
    (tail : Trace p.name y (p.rows.drop ((n+1)*size)) z) :
    Trace p.name x (p.rows.drop (n*size)) z := by
  rw [← RegExpLegacyParts.split_at]
  exact append.mpr ⟨y,(chunk_iff fromHere toThere).mpr ok,tail⟩

def PartsPass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (RegExpModifierParts.lex ss) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem parts_iff {strict effective} : PartsPass strict effective ↔
    RegExpLegacyParts.Pass strict effective :=
  ⟨fun ⟨a,ts,p,l,r,w⟩ => ⟨a,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,ts,p,l,r,w⟩ => ⟨a,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
