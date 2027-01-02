import FlowClassRegExpUnicodeCycle

/-! The same throw-and-inspect transaction serves a standalone
    assertion or any iteration. Existing heap cells survive both paths. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

def row : Stmt → Code Unit
  | .direct x => RegExpUnicodeError.ErrorFlow.row x
  | .loop b => cycle b b.low (b.high+1-b.low)

def Trace (h : World) (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row p) h) (Flow.VM.start (.done ()) t)

theorem more {n b} (known : Extends h) (ok : Iterates b h n t) : Extends t :=
  (sound known (Flow.VM.execution_iff.mp ((cycle_iff known).mpr ok))).2

theorem trace_iff {p} (known : Extends h) : Trace h p t ↔ Ran h p t := by
  rw [Trace,Flow.VM.execution_iff]
  induction p generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      cases x with
      | direct =>
        obtain ⟨hit,rfl⟩ := (RegExpUnicodeError.ErrorFlow.row_iff known).mp one
        exact .direct hit ((ih (preserved known)).mp tail)
      | loop =>
        have valid := (cycle_iff known).mp (Flow.VM.execution_iff.mpr one)
        exact .loop valid ((ih (more known valid)).mp tail)
    intro ran
    cases ran with
    | direct hit rest =>
      exact ⟨_,(RegExpUnicodeError.ErrorFlow.row_iff known).mpr ⟨hit,rfl⟩,
        (ih (preserved known)).mpr rest⟩
    | loop valid rest =>
      exact ⟨_,Flow.VM.execution_iff.mp ((cycle_iff known).mpr valid),
        (ih (more known valid)).mpr rest⟩

theorem append {xs ys} : Trace h (xs ++ ys) t ↔ ∃ u, Trace h xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem extends_iff {p} (known : Extends h) :
    Trace h p t ↔ Ran h p t ∧ Extends t := by
  rw [trace_iff known]
  refine ⟨fun ok => ⟨ok,?_⟩,And.left⟩
  induction ok with
  | nil => exact known
  | direct _ _ ih => exact ih (preserved known)
  | loop valid _ ih => exact ih (more known valid)

def Complete (p : Program) := ∃ t, Trace RegExpInvalid.initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,ok⟩ => ⟨RegExpEscape.installed,t,(extends_iff start).mp ok⟩,
    fun ⟨_,t,ok⟩ => ⟨t,(extends_iff start).mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpGuardScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpUnicodeLoop.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
