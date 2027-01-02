import FlowKeyedIteratorCommands

/-!
Each strictness variant starts from the iterator realm with its method
aliases installed. Retain the entire store including each suspended or
closed cursor, the tables and all publicly bound results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedIteratorComposition
open Values Objects Flow.Linear KeyedIterator
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry Scan)
open KeyedGate (Trace)
variable {s t : KeyedIterator.State} {h u : KeyedTable.State} {x coll : String}
  {i : ObjectId} {v : V} {view w : View} {it : KeyedIterator.Iterator}
  {scan : Scan} {table : Keyed.Table} {dest : Dest} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedIterator.Program}


def scriptPlan (xs : List Command) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem run_eq : store (scriptPlan xs) s = execute s xs :=
  KeyedSchedule.execute_eq run execute (fun _ => rfl) (fun _ _ _ => rfl) command_eq

theorem script_iff : Trace (scriptPlan xs) s () t ↔ Steps s xs t := by
  rw [Trace,store_trace,run_eq,steps_iff]

def File (p : KeyedIterator.Program) (t : KeyedIterator.State) :=
  Trace (scriptPlan p.body) {} () t

theorem file_iff : File p t ↔ Passed p t := script_iff

theorem program_iff : p.run = some t ↔ File p t := KeyedIterator.run_iff.trans file_iff.symm

theorem check_iff : p.both = true ↔ ∃ t, File p t :=
  KeyedIterator.check_iff.trans (exists_congr fun _ => file_iff.symm)

theorem unique (a : File p s) (b : File p t) : s = t := KeyedSchedule.unique a b

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith KeyedIterator.lexAll strict effective ts ∧
    KeyedIterator.parse ts = some p ∧ File p t

theorem pass_iff {src : String} : Pass strict src ↔ KeyedIterator.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedIterator.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedIterator.lexAll body = .ok ts) (read : KeyedIterator.parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith KeyedIterator.lexAll bind comment lex mode,read,ran⟩

end JsProof.Test262.KeyedIteratorComposition
