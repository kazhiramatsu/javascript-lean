import FlowKeyedEachCommands

/-!
Start from the original collection realm at the requested strictness.
The complete final environment agrees in each mode separately. The
shared source claim requires both executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEachComposition
open Values Objects Flow.Linear KeyedEach
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)
open KeyedGate (Trace)
variable {s t : KeyedEach.State} {h u : World} {x : String} {i : ObjectId} {v : V}
  {site : Site} {f : KeyedEach.Frame} {e : Entry} {err : Option Fault}
  {c : Call} {r : KeyedEach.History} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedEach.Program}


def scriptPlan (strict : Bool) (xs : List Command) := KeyedSchedule.schedule (command strict) xs

theorem append :
    Trace (scriptPlan strict (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan strict xs) s () u ∧ Trace (scriptPlan strict ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan strict xs) s () u) :
    ¬ Trace (scriptPlan strict (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem run_eq : store (scriptPlan strict xs) s = execute strict s xs :=
  KeyedSchedule.execute_eq (run strict) (execute strict) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun w c => command_eq strict c w)

theorem script_iff : Trace (scriptPlan strict xs) s () t ↔ Steps strict s xs t := by
  rw [Trace,store_trace,run_eq,steps_iff]

def File (strict : Bool) (p : KeyedEach.Program) (t : KeyedEach.State) :=
  Trace (scriptPlan strict p.body) {} () t

theorem file_iff : File strict p t ↔ Passed strict p t := script_iff

theorem check_iff : p.accept strict = true ↔ ∃ t, File strict p t :=
  KeyedEach.accepted_iff.trans (exists_congr fun _ => file_iff.symm)

theorem both_iff : p.both = true ↔ (∃ t, File false p t) ∧ (∃ t, File true p t) := by
  rw [Program.both,Bool.and_eq_true_iff,Program.sloppy,Program.strictOnly,check_iff,check_iff]

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith KeyedEach.lexAll strict effective ts ∧
    KeyedEach.parse ts = some p ∧ File strict p t

theorem pass_iff {src : String} : Pass strict src ↔ KeyedEach.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

variable {src header body : String} {ts : KeyedEach.Tokens}

theorem passMode (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEach.lexAll body = .ok ts) (read : KeyedEach.parse ts = some p)
    (checked : p.accept strict = true) : Pass strict (script strict src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith KeyedEach.lexAll bind comment lex strict,read,ran⟩

theorem passSloppy (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEach.lexAll body = .ok ts) (read : KeyedEach.parse ts = some p)
    (checked : p.sloppy = true) : Pass false (script false src) :=
  passMode bind comment lex read checked

theorem passStrict (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEach.lexAll body = .ok ts) (read : KeyedEach.parse ts = some p)
    (checked : p.strictOnly = true) : Pass true (script true src) :=
  passMode bind comment lex read checked

theorem passBoth (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEach.lexAll body = .ok ts) (read : KeyedEach.parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp checked
  cases mode
  · exact passSloppy bind comment lex read sloppy
  · exact passStrict bind comment lex read strict

end JsProof.Test262.KeyedEachComposition
