import FlowKeyedTableCommands

/-!
Build the optional subclass in the initial realm and run the
command stream in the resulting state. The file equivalence keeps
the full heap, collection tables, symbols and constant bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def scriptPlan (xs : List Command) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem script_iff : Trace (scriptPlan xs) s () t ↔ KeyedTable.Steps s xs t := by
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

theorem unique {u : KeyedTable.State} (a : Trace (scriptPlan xs) s () t)
    (b : Trace (scriptPlan xs) s () u) : t = u := KeyedSchedule.unique a b

def setup : Option Derived → Plan Unit
  | none => .done ()
  | some d =>
    fetch (ClassBuild.extendsParent realm (ctor d.kind)) fun parent =>
    fetch (ClassBuild.build parent.2 d.name parent.1) fun made =>
      .write {heap := made.2,cls := some (d,made.1)} (.done ())

theorem setup_eq (cls : Option Derived) : store (setup cls) {} = prepare cls := by
  cases cls with
  | none => rfl
  | some d =>
    rw [setup,store_fetch,prepare]
    apply continue_eq
    rintro ⟨parent,h⟩
    rw [store_fetch]
    rfl

theorem setup_iff {cls : Option Derived} :
    Trace (setup cls) {} () s ↔ Prepared s cls := by
  rw [Trace,store_trace,setup_eq,prepare_iff]

def program (p : KeyedTable.Program) := (setup p.cls).bind fun _ => scriptPlan p.commands

def File (p : KeyedTable.Program) (t : KeyedTable.State) := Trace (program p) {} () t

theorem file_iff : File p t ↔ KeyedTable.Passed p t := by
  rw [File,program,KeyedSchedule.joined]
  constructor
  · rintro ⟨⟨⟩,s,built,ran⟩;exact ⟨s,setup_iff.mp built,script_iff.mp ran⟩
  · rintro ⟨s,built,ran⟩;exact ⟨(),s,setup_iff.mpr built,script_iff.mpr ran⟩

theorem program_iff : p.run = some t ↔ File p t := KeyedTable.run_iff.trans file_iff.symm

theorem check_iff : p.both = true ↔ ∃ t, File p t :=
  KeyedTable.check_iff.trans (exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith KeyedTable.lexAll strict effective ts ∧ KeyedTable.parse ts = some p ∧ File p t

theorem pass_iff {src : String} : Pass strict src ↔ KeyedTable.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedTable.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedTable.lexAll body = .ok ts) (read : KeyedTable.parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith KeyedTable.lexAll bind comment lex mode,read,ran⟩

end JsProof.Test262.KeyedTableComposition
