import FlowClassRegExpEscapeTypeCall

/-! A single typeof check precedes a sequence of throwing calls. The
    heap carries all earlier argument objects and error identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeType.TypeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves checked check_effect)
open RegExpEscape (escapeRefs errorRef)
open Flow.UnicodeSchedule (createString creation_iff)
open StringCalls.ArgumentFlow (methods models)

def Trace (x : World) (xs : List Argument) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Ran x xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def program (p : Program) : Code Unit :=
  (path escapeRefs).bind fun _ =>
  (expectTrue (decide (IntrinsicType.typeOf callable (.object 5) = .primitive (.text p.tag)))).bind
    fun _ => Flow.Series.compile row p.args

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,read,more⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    obtain ⟨refs,rfl⟩ := (path_effect ..).run.mp read
    obtain ⟨_,_,type,last⟩ := Runs.bind_iff.mp more
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp type
    exact ⟨RegExpEscape.installed,resolves.mp refs,of_decide_eq_true ok,_,
      trace_iff.mp (Flow.VM.execution_iff.mpr last)⟩
  rintro ⟨_,refs,ok,_,ran⟩
  exact ⟨_,Flow.VM.execution_iff.mpr (.bind ((path_effect ..).run.mpr
    ⟨resolves.mpr refs,rfl⟩) (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok,rfl⟩)
      (Flow.VM.execution_iff.mp (trace_iff.mpr ran))))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpEscapeType.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpEscapeType.TypeFlow
