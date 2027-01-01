import FlowClassAccessAction
import FlowClassAccessInstall
import Test262ComputedAccess

/-! End-to-end accessor groups. A setter group resets only its counter.
    The table and trace remain visible to subsequent groups. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}

theorem steps_iff {X} {op : X → Command Unit} {rel : Store → X → Store → Prop}
    (correct : ∀ {s x u}, Runs machine (op x) s () u ↔ rel s x u) {xs} :
    Runs machine (Flow.Series.compile op xs) h () t ↔ Steps rel h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    · intro history; cases history; exact .done
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      exact .next (correct.mp one) (ih.mp tail)
    · intro history
      cases history with
      | next one tail => exact ⟨_,correct.mpr one,ih.mpr tail⟩

def group (setter : Bool) (g : Group) : Command Unit :=
  .read fun s =>
  .write (reset setter s) ((frame g).bind fun f =>
    (entries setter f g.entries).bind fun _ =>
    Flow.Series.compile (runAction f) g.operations)

theorem group_iff {setter g} : Runs machine (group setter g) h () t ↔
    Performed setter h g t := by
  rw [group,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,more⟩
    obtain ⟨⟨⟩,_,built,seen⟩ := Runs.bind_iff.mp more
    exact ⟨_,_,_,frame_iff.mp start,entries_iff.mp built,(steps_iff action_iff).mp seen⟩
  · rintro ⟨_,_,_,start,built,seen⟩
    exact ⟨_,_,frame_iff.mpr start,Runs.bind_iff.mpr
      ⟨(),_,entries_iff.mpr built,(steps_iff action_iff).mpr seen⟩⟩

def History (setter : Bool) (s : Store) (groups : List Group) (u : Store) :=
  Flow.VM.Trace expand (Flow.VM.start (Flow.Series.compile (group setter) groups) s)
    (Flow.VM.start (.done ()) u)

theorem history_iff {setter groups} : History setter h groups t ↔
    Steps (Performed setter) h groups t :=
  Flow.VM.execution_iff.trans (steps_iff group_iff)

theorem history_append {setter xs ys} : History setter h (xs ++ ys) t ↔
    ∃ u, History setter h xs u ∧ History setter u ys t :=
  Flow.Series.trace_append

variable {p : Program}

def Execution (p : Program) (t : Store) :=
  History p.setter initial p.groups t ∧ t.extra.supported = true

theorem unique (left : Execution p h) (right : Execution p t) : h = t :=
  ((Flow.VM.execution_iff.mp left.1).deterministic (Flow.VM.execution_iff.mp right.1)).2

theorem execution_iff : (∃ t, Execution p t) ↔ Effects p := by
  constructor
  · rintro ⟨_,ran,valid⟩
    exact ⟨_,history_iff.mp ran,valid⟩
  · rintro ⟨_,ran,valid⟩
    exact ⟨_,history_iff.mpr ran,valid⟩

theorem checked_iff : check p = true ↔ ∃ t, Execution p t :=
  (check_iff p).trans execution_iff.symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∃ t, Execution p t

theorem pass_iff {caller src} : Pass caller src ↔ ComputedAccess.Pass caller src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,effects⟩
    exact ⟨_,_,lexed,parsed,execution_iff.mpr effects⟩

end JsProof.Test262.ComputedAccess.AccessFlow
