import FlowClassRegExpModifierTest

/-! Each case preserves the scope returned by creation. The endpoint
    of any prefix fixes the full starting realm of the next case. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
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
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

def command (c : Case) : Plan Unit :=
  (createPlan c.source).bind fun a => .read fun u =>
    heapCell.embed (scriptPlan u.scope a.1 a.2 c.queries)

def step (r : Realm) (c : Case) (t : Realm) :=
  ∃ p i u h, createRx r c.source = some (p,i,u) ∧
    tests p i u.heap c.queries = some h ∧ {u with heap := h} = t

theorem step_iff {c r t} :
    Runs machine (command c) r () t ↔ step r c t := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨p,i⟩,u,start,ran⟩
    have created := create_iff.mp start
    rw [Flow.Runs.read_iff,heapCell.frame] at ran
    obtain ⟨h,seen,eq⟩ := ran
    exact ⟨p,i,u,h,created,(queries_iff (entered created).flags).mp seen,eq⟩
  · rintro ⟨p,i,u,h,created,seen,rfl⟩
    refine ⟨(p,i),u,create_iff.mpr created,Flow.Runs.read_iff.mpr ?_⟩
    exact heapCell.frame.mpr ⟨h,(queries_iff (entered created).flags).mpr seen,rfl⟩

def Trace (r : Realm) (cs : Program) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command cs) r)
    (Flow.VM.start (.done ()) t)

theorem append {r t cs tail} :
    Trace r (cs ++ tail) t ↔ ∃ u, Trace r cs u ∧ Trace u tail t :=
  Flow.Series.trace_append

theorem trace_iff {r cs t} : Trace r cs t ↔ execute r cs = some t := by
  rw [Trace,Flow.VM.execution_iff]
  induction cs generalizing r with
  | nil =>
    rw [Flow.Series.empty,execute]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,execute]
    constructor
    · rintro ⟨mid,first,tail⟩
      obtain ⟨p,i,u,h,created,checked,rfl⟩ := step_iff.mp first
      rw [created]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [checked]
      exact ih.mp tail
    · intro done
      obtain ⟨⟨p,i,u⟩,created,rest⟩ := Assign.bind_some_iff.mp done
      obtain ⟨h,checked,tail⟩ := Assign.bind_some_iff.mp rest
      exact ⟨_,step_iff.mpr ⟨p,i,u,h,created,checked,rfl⟩,ih.mpr tail⟩

end JsProof.Test262.RegExpModifier.ModifierFlow
