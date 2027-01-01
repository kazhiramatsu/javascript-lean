import FlowKeyedRecordCommands

/-!
The initial state is the profile's ordinary method realm with an
empty set-data registry. Each declaration and assertion consumes
the heap and auxiliary state returned by its predecessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


def scriptPlan (xs : List Cmd) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem script_iff : Trace (scriptPlan xs) s () t ↔ KeyedRecord.Steps s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok;cases (KeyedSchedule.finish.mp ok).2;exact .nil
    · intro ok;cases ok;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | cons x rest ih =>
    change Trace ((command x).bind fun _ => scriptPlan rest) s () t ↔ _
    rw [KeyedSchedule.joined]
    constructor
    · rintro ⟨⟨⟩,_,first,tail⟩;exact .next (command_iff.mp first) (ih.mp tail)
    · intro ok
      cases ok with
      | next first tail => exact ⟨(),_,command_iff.mpr first,ih.mpr tail⟩

theorem unique {u : KeyedRecord.State} (a : Trace (scriptPlan xs) s () t)
    (b : Trace (scriptPlan xs) s () u) : t = u := KeyedSchedule.unique a b

def File (p : KeyedRecord.Program) (t : KeyedRecord.State) := Trace (scriptPlan p.body) {} () t

theorem file_iff : File p t ↔ KeyedRecord.Passed p t := script_iff

theorem program_iff : p.run = some t ↔ File p t := KeyedRecord.run_iff.trans file_iff.symm

theorem check_iff : p.both = true ↔ ∃ t, File p t :=
  KeyedRecord.check_iff.trans (exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith KeyedRecord.lexAll strict effective ts ∧ KeyedRecord.parse ts = some p ∧ File p t

theorem pass_iff {src : String} : Pass strict src ↔ KeyedRecord.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedRecord.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedRecord.lexAll body = .ok ts) (read : KeyedRecord.parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith KeyedRecord.lexAll bind comment lex mode,read,ran⟩

end JsProof.Test262.KeyedRecordComposition
