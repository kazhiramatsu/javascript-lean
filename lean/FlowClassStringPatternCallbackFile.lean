import FlowClassStringPatternCallbackTable

/-! Install the callback and its prototype, then read the same binding
    after resolving replace. The trace includes each call and runs the
    ordinary matcher again on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringPatternReplace (text)
open StringPatternTemplate.TemplateFlow (plus plus_iff)
open Values (Text)

open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringPatternBorrow (initial)
open StringScripts.StringFlow (allocate)
open RegExpMatch.AccessFlow (check_effect checked)
open StringPatternReplace.ReplaceFlow (build build_iff verify verify_iff getMethod getMethod_iff)

def setup (d : Declaration) : Code Unit :=
  .read fun h => fetch (h.node globalId) fun o =>
    insist (decide (o.own (key d.name) = none) && o.extensible) <|
    (allocate (node d)).bind fun _ =>
    (allocate parent).bind fun _ =>
    .read fun u => .write (u.setNode globalId (assign d o).target) (.done ())

theorem setup_effect (d) :
    effect (setup d) initial = (install d).map Flow.Linear.Commands.receipt := by
  let o := (initial.node globalId).getD {}
  have hit : initial.node globalId = some o := rfl
  rw [setup,effect,hit,install]
  change effect (insist (decide (o.own (key d.name) = none) && o.extensible) _) _ = _
  dsimp only
  cases guardEq : decide (o.own (key d.name) = none) && o.extensible <;> rfl

theorem setup_iff {d t} : Runs machine (setup d) initial () t ↔ Installed d t := by
  rw [Flow.Linear.runs_iff,setup_effect]
  constructor
  · intro ok
    cases hit : install d with
    | none => rw [hit] at ok; cases ok
    | some x => rw [hit] at ok; cases ok; exact installed hit
  rintro ⟨o,found,fresh,free,rfl,_⟩
  rw [install,found]
  dsimp only [Option.getD]
  rw [decide_eq_true fresh,free]
  rfl

def program (p : Program) : Code Unit :=
  (setup p.declaration).bind fun _ =>
    (build p.regexp).bind fun r =>
      (getMethod p.subject).bind fun _ =>
        (RegExpMatch.AccessFlow.check (binding p.declaration)).bind fun _ =>
          verify (table r p.declaration) (library r p.declaration)
            r p.subject (.object fn) p.expected

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨w,trace⟩
    obtain ⟨_,h,start,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨r,t,made,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,u,found,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,v,hit,call⟩ := Runs.bind_iff.mp rest
    obtain ⟨bound,rfl⟩ := (check_effect ..).run.mp hit
    exact ⟨h,r,t,v,w,setup_iff.mp start,build_iff.mp made,getMethod_iff.mp found,
      checked.mp bound,(verify_iff (lib := library r p.declaration) (models r _) fires).mp call⟩
  rintro ⟨h,r,t,u,w,start,made,found,bound,call⟩
  exact ⟨w,Flow.VM.execution_iff.mpr (.bind (setup_iff.mpr start) (.bind (build_iff.mpr made)
    (.bind (getMethod_iff.mpr found) (.bind ((check_effect ..).run.mpr ⟨checked.mpr bound,rfl⟩)
      ((verify_iff (lib := library r p.declaration) (models r _) fires).mpr call)))))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPatternCallback.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternCallback.CallbackFlow
