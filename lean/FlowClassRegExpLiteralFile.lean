import FlowClassRegExpAllocate
import Test262RegExpLiteral

/-! The observations run on the actual call result. For arrays the
    provenance hypothesis follows from committed matcher executions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLiteral.LiteralFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpCursor.CursorFlow (ArrayResult methods models committed)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff validateAt validate_effect validated_iff)

open RegExpCursor (Context Invoked)
open RegExpCursor.CursorFlow (member member_iff fresh Trace launch launched)

def readResult (c : Call) (rx : Context) : Code Unit :=
  (member rx c.method (.done (.primitive c.input))).bind fun
  | .normal v => observeValue v c.goal
  | _ => .blocked "abrupt matcher result"

theorem readResult_iff {c rx h t} : Runs machine (readResult c rx) h () t ↔ Checked rx h c t := by
  have agrees (s) : effect (.done (.primitive c.input) : Code V) s = c.argument s := rfl
  rw [readResult,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,u,run,obs⟩
    have hit := (member_iff agrees).mp run
    cases out with
    | normal v => exact ⟨v,u,hit,(observe_iff (fresh hit)).mp obs⟩
    | _ => cases obs
  rintro ⟨v,u,hit,obs⟩
  exact ⟨.normal v,u,(member_iff agrees).mpr hit,(observe_iff (fresh hit)).mpr obs⟩

def Complete (p : Program) := ∃ t, Trace initial (launch p.source (readResult p.call)) t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  have f (t) := (launched (s := p.source) (h := initial) (k := readResult p.call)
    (t := t)).trans readResult_iff
  have entry := RegExpCursor.allocated p.source initial
  unfold Complete Verified
  generalize RegExpCursor.create p.source initial = recd at entry f ⊢
  rcases recd with ⟨c,u⟩
  exact ⟨fun ⟨t,run⟩ => ⟨entry.1,entry.2.1,entry.2.2,t,(f t).mp run⟩,
    fun ⟨_,_,_,t,seen⟩ => ⟨t,(f t).mpr seen⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpLiteral.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpLiteral.LiteralFlow
