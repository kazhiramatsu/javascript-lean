import FlowClassRegExpCopyFrame

/-! Each row has two construction phases and an ordered query list.
    The next row receives the exact heap and both slot insertions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open RegExpModifier (tests Tested tested)
open RegExpModifier.ModifierFlow (scriptPlan queries_iff tested_again)

def noEffects : Code Unit := .done ()

theorem direct_arg : Represents noEffects (fun _ => True) := by
  intro h t
  constructor
  · intro done
    cases done
    exact ⟨trivial,rfl⟩
  rintro ⟨_,rfl⟩
  exact .done

def row (c : Case) : Plan Unit :=
  (clone noEffects c.request).bind fun a =>
    heapCell.embed (scriptPlan a.final.scope a.second a.j c.queries)

def Step (r : Realm) (c : Case) (t : Realm) : Prop :=
  ∃ a h, Direct r c.request a ∧ tests a.second a.j a.final.heap c.queries = some h ∧
    {a.final with heap := h} = t

theorem row_iff {r c t} (known : Native r.heap) : Runs machine (row c) r () t ↔ Step r c t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,made,more⟩
    obtain ⟨d,_,eq⟩ := (clone_iff direct_arg known).mp made
    rw [← eq,heapCell.frame] at more
    obtain ⟨h,ok,last⟩ := more
    exact ⟨a,h,d,(queries_iff (entered d.2.2.2).flags).mp ok,last⟩
  rintro ⟨a,h,d,see,rfl⟩
  exact ⟨a,_,(clone_iff direct_arg known).mpr ⟨d,trivial,rfl⟩,
    heapCell.frame.mpr ⟨h,(queries_iff (entered d.2.2.2).flags).mpr see,rfl⟩⟩

theorem Step.next {r c t} (d : Step r c t) (known : Native r.heap) :
    Native t.heap ∧ ∃ a h, copied r c.request = some a ∧
      tests a.second a.j a.final.heap c.queries = some h ∧ {a.final with heap := h} = t := by
  obtain ⟨a,h,made,observed,rfl⟩ := d
  have clone := made.records known
  have source := cloned clone
  exact ⟨known.tested source (tested source.target.flags observed),a,h,clone,observed,rfl⟩

def Trace (r : Realm) (cs : Program) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile row cs) r)
    (Flow.VM.start (.done ()) t)

theorem append {r t cs more} : Trace r (cs ++ more) t ↔ ∃ u, Trace r cs u ∧ Trace u more t :=
  Flow.Series.trace_append

theorem finished {r cs t} (known : Native r.heap) (trace : Trace r cs t) :
    Native t.heap ∧ execute r cs = some t := by
  rw [Trace,Flow.VM.execution_iff] at trace
  induction cs generalizing r with
  | nil =>
    rw [Flow.Series.empty] at trace
    cases trace
    exact ⟨known,rfl⟩
  | cons c cs ih =>
    obtain ⟨u,head,tail⟩ := Flow.Series.cons.mp trace
    obtain ⟨mark,a,h,copy,seen,eq⟩ := ((row_iff known).mp head).next known
    obtain ⟨last,complete⟩ := ih mark tail
    refine ⟨last,?_⟩
    rw [execute,copy]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [seen]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq,complete]

end JsProof.Test262.RegExpCopy.CopyFlow
