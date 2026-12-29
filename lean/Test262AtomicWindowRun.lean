import Test262AtomicWindowMailbox

/-!
Equivalent executable and relational presentations. A complete receipt schedule exists. Every completed FIFO schedule gives the same checks. Only the first result depends on the unnotified synchronous timeout rule of the 2023 edition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)

open AtomicAgent (Steps Finished)
open AtomicSuspend (admit syncTail2025 notified)

def run (_strict : Bool) (p : Program) := consume p p.worker.reports

structure Produced (little : Bool) (w : Worker) (reports : List Text) (h : Bytes)
    (calls : Events) : Prop where
  initialResults : Opened little zeros 1 []
  later : ∃ texts, Loop little (initial little zeros) [] w.arrows texts h calls ∧
    reports = (w.a ++ timed)::(w.b ++ mismatch)::((texts.map (w.c ++ ·)) ++ [w.last])

theorem produced (little : Bool) (w : Worker) :
    Produced little w w.reports (visit little (initial little zeros) w.arrows)
      (w.arrows.foldl advance []) := by
  refine ⟨opened _ _ (fun bad => by cases bad),_,loop little _ _ _,?_⟩
  rw [List.map_map]
  rfl

theorem Produced.unique (ok : Produced little w xs h calls) :
    xs = w.reports ∧ h = visit little (initial little zeros) w.arrows ∧
    calls = w.arrows.foldl advance [] := by
  obtain ⟨_,step,out⟩ := ok.later
  obtain ⟨rfl,bytes,t⟩ := step.determined
  exact ⟨by rw [out,List.map_map]; rfl,bytes,t⟩

structure Difference (p : Program) : Prop where
  firstReturn : finish2023 1 [] 0 0 .zero = some (timed,[])
  literalTail : syncTail2025 (admit 1 []) = (notified,[.blocking 1])
  different : same (p.worker.a ++ notified) p.first ≠ true

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  valid : Checked p p.worker.reports n
  exactCount : n = p.worker.arrows.length + 2
  execution : ∀ little, ∃ h calls, Produced little p.worker p.worker.reports h calls
  agrees : ∀ schedule last, Steps (startMail p.worker.reports) schedule last →
    Finished last → Checked p last.received n
  finite : ∃ schedule last, Steps (startMail p.worker.reports) schedule last ∧
    Finished last ∧ Checked p last.received n
  edition : Difference p

theorem distinct_results (ok : same (p.worker.a ++ timed) p.first = true) : Difference p := by
  refine ⟨rfl,rfl,?_⟩
  intro bad
  have first := (Harness.same_iff _ _).mp ok
  have other := (Harness.same_iff _ _).mp bad
  have diff : timed ≠ notified := by decide
  exact diff (List.append_cancel_left (Datum.text.inj (first.trans other.symm)))

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    have valid := consume_iff.mp ok
    obtain ⟨_,_,steps,done,all⟩ := continuable (reports := p.worker.reports) .done
    refine ⟨valid,?_,fun little => ⟨_,_,produced little _⟩,
      fun _ _ seq endState => (delivered seq endState).symm ▸ valid,⟨_,_,steps,done,
      all.symm ▸ valid⟩,?_⟩
    · unfold Worker.reports at valid
      cases valid with
      | done _ _ last =>
        have count := last.size.1
        rw [Worker.remaining,List.length_append,List.length_map,List.length_singleton] at count
        exact congrArg (· + 2) (Nat.add_right_cancel count).symm
    · unfold Worker.reports at valid
      cases valid with
      | done first _ _ => exact distinct_results first
  · intro ran
    exact consume_iff.mpr ran.valid

end JsProof.Test262.AtomicWindow
