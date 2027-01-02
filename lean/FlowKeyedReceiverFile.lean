import FlowKeyedReceiverGate

/-!
Only the helper selected by the source may certify a script. Every
accepted file has a VM trace, and the original declarative claims
suffice to construct a trace in each of the three modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertComposition
open Values Objects Flow.Linear KeyedInsert
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Reply Leaf Base)
open KeyedTableComposition (expect)
open KeyedShape (Helper)
open KeyedGate (Trace)
open KeyedProbe (discard)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {site : Site} {c : Claim}
  {xs ys : List Command} {p : KeyedInsert.Program} {use : Helper} {strict : Bool}


def scriptPlan (xs : List Command) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem script_iff : Trace (scriptPlan xs) s () t ↔ Steps s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ran;cases (KeyedSchedule.finish.mp ran).2;exact .done
    · intro ok;cases ok;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | cons c cs ih =>
    change Trace ((command c).bind fun _ => scriptPlan cs) s () t ↔ _
    rw [KeyedProbe.then_iff]
    constructor
    · rintro ⟨_,one,tail⟩;exact .more (command_iff.mp one) (ih.mp tail)
    · intro ok;cases ok with
      | more one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

theorem sequence_iff : KeyedInsert.sequence s xs = some t ↔ Steps s xs t := by
  refine ⟨sequence_sound,?_⟩
  intro ok;induction ok with
  | done => rfl
  | more first _ ih => exact repack (run_iff.mpr first) ih

def program : KeyedInsert.Program → Query.Op Unit
  | .metadata a c => metadata a c
  | .constructor a answer args => construct a answer args
  | .gates cs => discard initial (scriptPlan cs)

theorem success_iff : Query.eval (program p) = some () ↔ Success p := by
  cases p with
  | metadata => exact metadata_iff
  | constructor => exact construct_iff
  | gates cs =>
    rw [program,KeyedProbe.done_iff,Success]
    exact exists_congr fun _ => script_iff

theorem execution_iff : execute p = some () ↔ Success p := by
  refine ⟨execute_sound,?_⟩
  cases p with
  | metadata => rw [execute,← metadata_eq];exact metadata_iff.mpr
  | constructor => rw [execute,← construct_eq];exact construct_iff.mpr
  | gates cs => rintro ⟨t,ok⟩;exact repack (sequence_iff.mpr ok) rfl

def File (use : Helper) (p : KeyedInsert.Program) :=
  p.helper = use ∧ Trace (program p) () () ()

theorem file_iff : File use p ↔ Passed use p := by
  rw [File,Trace,Query.trace,success_iff,Passed]

theorem check_iff : p.accept use = true ↔ File use p := by
  rw [file_iff]
  refine ⟨accept_sound,?_⟩
  rintro ⟨eq,ok⟩
  rw [Program.accept,execution_iff.mpr ok,decide_eq_true eq];rfl

def Pass (use : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedInsert.lexAll strict effective ts ∧
    KeyedInsert.parse ts = some p ∧ File use p

theorem pass_iff {src : String} : Pass use strict src ↔ KeyedInsert.Pass use strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedInsert.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedInsert.lexAll body = .ok ts) (read : KeyedInsert.parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedInsert.lexAll bind comment lex mode,read,check_iff.mp checked⟩

end JsProof.Test262.KeyedInsertComposition
