import FlowClassRegExpCursorSetup

/-! The observation follows setup and method execution in the same
    heap. The TypeError case observes the resulting state unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCursor.CursorFlow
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
open RegExpMatch.AccessFlow (path path_effect check_effect assign assign_effect assigned)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open RegExpExec (lastKey)
open StringFlags.FlagFlow (handler handles)
open StringScripts.StringFlow (allocate entries entries_effect)
open Flow.DescriptorEffect (define define_iff)

open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def examine (i : ObjectId) : Objects.Completion V → Expected → Code Unit
  | .typeError,.typeError => .done ()
  | .normal (.primitive d),.value want => expectTrue (Harness.same d want)
  | .normal _,.offset want => sample i lastKey want
  | .normal (.object a),.array len item =>
    (sample a Assign.lengthKey len).bind fun _ => sample a RegExpExec.zeroKey item
  | _,_ => .blocked "inapplicable cursor assertion"

theorem examine_effect (i result expected h) :
    Confirms h (examine i result expected) (inspect i h result expected) := by
  rcases result with (d|i|v)|_|_ <;> cases expected <;> try rfl
  all_goals first
    | exact Confirms.test _ _
    | exact sample_effect ..
    | exact (sample_effect ..).conj (sample_effect ..)

theorem observed_iff {i h result expected} :
    inspect i h result expected = true ↔ Observed i h result expected := by
  refine ⟨observed,?_⟩
  intro ok
  cases ok with
  | typeError => rfl
  | value hit => exact hit
  | offset saw => rw [inspect]; exact saw_iff.mpr saw
  | array a b => exact Bool.and_eq_true _ _ |>.mpr ⟨saw_iff.mpr a,saw_iff.mpr b⟩

def line (p : Program) (c : Context) : Code Unit :=
  (setup c.id p.setup).bind fun _ =>
  (member c p.method (.done (.primitive (.text p.input)))).bind fun result =>
    examine c.id result p.expected

theorem line_iff {p c h t} : Runs machine (line p c) h () t ↔ Checked c h p t := by
  have input (h) : effect (.done (.primitive (.text p.input)) : Code V) h = argument p.input h := rfl
  rw [line,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,go⟩
    obtain ⟨out,v,ran,check⟩ := Runs.bind_iff.mp go
    obtain ⟨seen,rfl⟩ := (examine_effect ..).run.mp check
    exact ⟨u,out,setup_iff.mp first,(member_iff input).mp ran,observed_iff.mp seen⟩
  rintro ⟨u,out,first,ran,seen⟩
  exact ⟨(),u,setup_iff.mpr first,Runs.bind_iff.mpr
    ⟨out,t,(member_iff input).mpr ran,(examine_effect ..).run.mpr ⟨observed_iff.mpr seen,rfl⟩⟩⟩

def Complete (p : Program) := ∃ t, Trace initial (launch p.source (line p)) t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  have f (t) := (launched (s := p.source) (h := initial) (k := line p) (t := t)).trans line_iff
  unfold Complete Verified
  generalize create p.source initial = recd at f ⊢
  rcases recd with ⟨c,u⟩
  exact ⟨fun ⟨t,run⟩ => ⟨t,(f t).mp run⟩,fun ⟨t,seen⟩ => ⟨t,(f t).mpr seen⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCursor.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCursor.CursorFlow
