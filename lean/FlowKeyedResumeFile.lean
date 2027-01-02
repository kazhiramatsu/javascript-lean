import FlowKeyedResumeCommands

/-!
The name of the collection is fixed at file scope. Every suffix sees
the exact heap, table and suspended iterators produced by its prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeComposition
open Values Objects Flow.Linear KeyedResume
open GeneratorMeta (V key)
open KeyedIterator (Iterator State View iterProto nextId method)
open KeyedTable (Brand bound)
open KeyedIteratorComposition (data ask ask_eq)
open Generator (Phase Located Valid)
open KeyedGate (Trace)
variable {s t : State} {x : String} {i : ObjectId} {v : V} {r : Receiver}
  {b : Brand} {g : Located Iterator} {out : Objects.Completion V} {form : Option View}
  {p : KeyedResume.Program} {a : Action} {xs ys : List Action} {strict : Bool}


def scriptPlan (x : String) (xs : List Action) := KeyedSchedule.schedule (command x) xs

theorem append :
    Trace (scriptPlan x (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan x xs) s () u ∧ Trace (scriptPlan x ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan x xs) s () u) :
    ¬ Trace (scriptPlan x (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem run_eq : store (scriptPlan x xs) s = run x s xs :=
  KeyedSchedule.execute_eq (fun s a => step s x a) (run x) (fun _ => rfl) (fun _ _ _ => rfl)
    (command_eq x)

theorem script_iff : Trace (scriptPlan x xs) s () t ↔ Steps x s xs t := by
  rw [Trace,store_trace,run_eq,run_iff]

def program (p : KeyedResume.Program) :=
  (setup p).bind fun _ => scriptPlan p.name p.body

def File (p : KeyedResume.Program) (t : State) := Trace (program p) initial () t

theorem file_iff : File p t ↔ Completed p t := by
  rw [File,program,KeyedSchedule.joined]
  constructor
  · rintro ⟨_,s,left,right⟩;exact ⟨s,setup_iff.mp left,script_iff.mp right⟩
  · rintro ⟨s,left,right⟩;exact ⟨(),s,setup_iff.mpr left,script_iff.mpr right⟩

theorem program_iff : execute p = some t ↔ File p t := execute_iff.trans file_iff.symm

theorem check_iff : verify p = true ↔ ∃ t, File p t :=
  verified.trans (exists_congr fun _ => file_iff.symm)

theorem unique (a : File p s) (b : File p t) : s = t := KeyedSchedule.unique a b

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith KeyedResume.lexAll strict effective ts ∧
    KeyedResume.parse ts = some p ∧ File p t

theorem pass_iff {src : String} : Pass strict src ↔ KeyedResume.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedResume.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedResume.lexAll body = .ok ts) (read : KeyedResume.parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp yes
  exact ⟨ts,p,z,lexedWith KeyedResume.lexAll bind comment lex mode,read,ran⟩

end JsProof.Test262.KeyedResumeComposition
