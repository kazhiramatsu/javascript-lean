import FlowClassRegExpRow

/-! An exact equivalence for all effective sources. All rows operate on
    the same literal, even after a reassignment of lastIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpArray.ArrayFlow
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
open RegExpMatch.AccessFlow (path path_effect resolves load load_effect assign assign_effect assigned)
open RegExpCursor.CursorFlow (ArrayResult prepare prepare_effect prepared request request_effect
  request_iff origin)
open RegExpCursor (Context)
open RegExpUnit (indexKey inputKey)

def create (s : RegExpSyntax.Literal) : Code Context :=
  (StringScripts.StringFlow.allocate StringFlags.literal).bind fun i => .done ⟨i,s.code⟩

theorem create_effect (s h) : effect (create s) h = some (RegExpCursor.create s h) := rfl

def program (p : Program) : Code Unit :=
  (create p.source).bind fun c => Flow.Series.compile (command c) p.rows

def Trace (p : Program) (w : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) (RegExpOperand.start p.hoisted))
    (Flow.VM.start (.done ()) w)

theorem trace_path {p w} : Trace p w ↔ Path (start p).1 (start p).2 p.rows w := by
  rw [Trace,Flow.Linear.trace_iff,program,sequence,create_effect,Path,Flow.Linear.trace_iff]
  rfl

def Complete (p : Program) := ∃ w, Trace p w

theorem complete_iff {p} : Complete p ↔ Verified p := by
  exact ⟨fun ⟨_,run⟩ => ⟨_,path_iff.mp (trace_path.mp run)⟩,
    fun ⟨_,run⟩ => ⟨_,trace_path.mpr (path_iff.mpr run)⟩⟩

theorem check_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨w,run⟩
  rw [check,path_execute.mp (trace_path.mp run)]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ RegExpArray.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpArray.ArrayFlow
