import Test262ChainFlow
import FlowOptionalRun
import FlowLinearChange
import FlowSeries

/-!
Each assertion starts with the previous heap. A thrown completion
ends the script without an assertion receipt. The final event list
checks the exact receiver and argument history of the entire script.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.ChainFlow.Machine
open GeneratorMeta (V)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Flow.Linear (effect sequence action)
variable {S I A B C : Type}
open Flow.Linear (insist store store_bind store_read store_fetch store_iff)


def probe (q : Query) : Flow.Linear.Code World Unit :=
  .read fun s =>
    Flow.Linear.fetch (q.base.value s) fun v =>
      (evaluate (Methods.ofOps ops) (.value v) q.links).bind fun
      | .normal actual => insist (agrees q.expected actual) (.done ())
      | _ => .blocked "abrupt optional chain"

variable {q : Query} {s t : World} {qs xs ys : List Query}

theorem probe_iff : Flow.Runs Flow.Linear.machine (probe q) s () t ↔ Checked s q t := by
  rw [store_iff,probe,store_read,store_fetch]
  constructor
  · intro ok
    obtain ⟨v,base,run⟩ := GeneratorMeta.unpack ok
    rw [store_bind,eval_eq (of_ops ops)] at run
    obtain ⟨⟨tag,w⟩,ran,last⟩ := GeneratorMeta.unpack run
    cases tag with
    | normal x =>
      change store (insist (agrees q.expected x) (.done ())) w = some t at last
      cases eq : agrees q.expected x with
      | false => rw [eq] at last; cases last
      | true =>
        rw [eq] at last
        cases last
        exact ⟨_,x,base,run_iff.mp ran,eq⟩
    | _ => cases last
  · rintro ⟨v,x,base,ran,ok⟩
    refine GeneratorMeta.repack base ?_
    rw [store_bind,eval_eq (of_ops ops)]
    refine GeneratorMeta.repack (run_iff.mpr ran) ?_
    change store (insist (agrees q.expected x) (.done ())) t = some t
    rw [ok]
    rfl

def Execution (h : World) (queries : List Query) (last : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile probe queries) h)
    (Flow.VM.start (.done ()) last)

theorem execution_iff : Execution s qs t ↔ Series s qs t := by
  rw [Execution,Flow.VM.execution_iff]
  induction qs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨by rintro rfl; exact .nil,by intro h; cases h; rfl⟩
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,rest⟩
      exact .cons (probe_iff.mp one) (ih.mp rest)
    · intro h
      cases h with
      | cons one rest => exact ⟨_,probe_iff.mpr one,ih.mpr rest⟩

theorem split : Execution s (xs ++ ys) t ↔ ∃ u, Execution s xs u ∧ Execution u ys t :=
  Flow.Series.trace_append

def File (p : Program) : Prop :=
  ∃ h last, p.setup.prepare = some h ∧ Execution h p.probes last ∧ last.extra.events = p.setup.events

theorem file_iff {strict p} : File p ↔ Effects strict p :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr execution_iff Iff.rfl)

def Pass (mode : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex mode src ts ∧ parse ts = some p ∧ File p

theorem pass_iff {mode src} : Pass mode src ↔ ChainFlow.Pass mode src :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl file_iff)

end JsProof.Test262.ChainFlow.Machine
