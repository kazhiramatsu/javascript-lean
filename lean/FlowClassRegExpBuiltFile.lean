import FlowClassRegExpBuiltRead

/-! The same instance is used for all observations in every replay.
    Rendering is a parameter only of the reads, so the constructor
    result is independent of this choice. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBuilt.BuiltFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open RegExpDisplay (Render)
open Values (Datum)
open RegExpObservation (Field)
open RegExpCoercion (Invocation)
open RegExpCoercion.CoerceFlow (construct construct_iff)
open StringScripts (World)
open StringScripts.StringFlow (Code V)

def statements (b : Built) (render : Render) : List Probe → Code Unit
  | [] => .done ()
  | q :: qs => (statement b q render).bind fun _ => statements b render qs

theorem append {b r xs ys t} (prefixRun : Runs machine (statements b r xs) b.heap () b.heap)
    (rest : Runs machine (statements b r ys) b.heap () t) :
    Runs machine (statements b r (xs ++ ys)) b.heap () t := by
  induction xs with
  | nil => exact rest
  | cons x xs ih =>
    obtain ⟨_,_,hit,more⟩ := Runs.bind_iff.mp prefixRun
    obtain ⟨_,eq⟩ := statement_iff.mp hit
    rw [eq] at hit more
    exact .bind hit (ih more)

theorem statements_iff {b xs} :
    (∀ r, ∃ t, Runs machine (statements b r xs) b.heap () t) ↔ Checked b xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ => .nil,fun _ _ => ⟨_,.done⟩⟩
  | cons q qs ih =>
    constructor
    · intro all
      have split (r) : Saw b q r ∧ ∃ t, Runs machine (statements b r qs) b.heap () t := by
        obtain ⟨t,ran⟩ := all r
        obtain ⟨_,_,hit,more⟩ := Runs.bind_iff.mp ran
        obtain ⟨head,eq⟩ := statement_iff.mp hit
        rw [eq] at more
        exact ⟨head,t,more⟩
      exact .cons (fun r => (split r).1) (ih.mp fun r => (split r).2)
    intro good r
    cases good with
    | cons head tail =>
      obtain ⟨t,rest⟩ := ih.mpr tail r
      exact ⟨t,.bind (statement_iff.mpr ⟨head r,rfl⟩) rest⟩

def program (p : Program) (r : Render) : Code Unit :=
  (make p.input).bind fun b => statements b r p.probes

def Complete (p : Program) :=
  ∀ r, ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p r) (RegExpCoercion.initial p.input))
    (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · intro complete
    obtain ⟨_,trace⟩ := complete (fun _ => [])
    obtain ⟨b,_,first,_⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨built,eq⟩ := make_iff.mp first
    rw [← eq,Flow.Linear.runs_iff] at first
    refine ⟨b,built,statements_iff.mp ?_⟩
    intro r
    obtain ⟨t,trace⟩ := complete r
    obtain ⟨_,_,second,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    rw [Flow.Linear.runs_iff,first] at second
    cases second
    exact ⟨t,rest⟩
  rintro ⟨b,created,seen⟩ r
  obtain ⟨t,rest⟩ := statements_iff.mpr seen r
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind (make_iff.mpr ⟨created,rfl⟩) rest)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpBuilt.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpBuilt.BuiltFlow
