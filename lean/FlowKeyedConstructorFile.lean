import FlowKeyedConstructorCommands

/-!
Zero extra steps use the original checker's per-test budget of 24.
For the unbounded predicate, a single sufficiently large extension works
simultaneously for every exercise in a finite script. Acceptance still
requires the original helper choice and both lexing and parsing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstructorComposition
open Values Objects Flow.Linear KeyedConstructor
open GeneratorMeta (V key repack unpack)
open KeyedTable (Brand Leaf)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedConstructor.State} {h u : World} {x : Exercise}
  {out : End Registers} {fuel : Nat} {cmd : Cmd} {scope : KeyedConstructor.Scope}
  {xs ys : List Cmd} {p : KeyedConstructor.Program} {strict helpers : Bool}


def scriptPlan (fuel : Nat) (xs : List Cmd) := KeyedSchedule.schedule (command fuel) xs

theorem append :
    Trace (scriptPlan fuel (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan fuel xs) s () u ∧ Trace (scriptPlan fuel ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan fuel xs) s () u) :
    ¬ Trace (scriptPlan fuel (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem script_sound (ran : Trace (scriptPlan fuel xs) s () t) : Steps s xs t := by
  induction xs generalizing s with
  | nil => cases (KeyedSchedule.finish.mp ran).2;exact .nil
  | cons x rest ih =>
    change Trace ((command fuel x).bind fun _ => scriptPlan fuel rest) s () t at ran
    obtain ⟨⟨⟩,u,first,last⟩ := KeyedSchedule.joined.mp ran
    exact .next (command_sound first) (ih last)

theorem script_complete (ok : Steps s xs t) :
    Enough fun f => Trace (scriptPlan f xs) s () t := by
  induction ok with
  | nil => exact ⟨0,fun _ _ => KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩
  | @next s u x rest z first _ ih =>
    apply ((command_complete first).combine ih).map
    intro f both
    change Trace ((command f x).bind fun _ => scriptPlan f rest) s () z
    exact KeyedSchedule.joined.mpr ⟨(),u,both.1,both.2⟩

theorem script_iff : (∃ f, Trace (scriptPlan f xs) s () t) ↔ Steps s xs t :=
  ⟨fun ⟨_,ran⟩ => script_sound ran, fun ok => (script_complete ok).once⟩

theorem run_eq : store (scriptPlan 0 xs) s = execute s xs :=
  KeyedSchedule.execute_eq run execute (fun _ => rfl) (fun _ _ _ => rfl)
    (fun w c => command_eq c w)

theorem program_iff :
    p.run = some t ↔ Trace (scriptPlan 0 p.body) start () t := by
  rw [Program.run,Trace,store_trace,run_eq]

def FileAt (helpers : Bool) (fuel : Nat) (p : KeyedConstructor.Program) : Prop :=
  p.helper = helpers ∧ ∃ t, Trace (scriptPlan fuel p.body) start () t

def File (helpers : Bool) (p : KeyedConstructor.Program) : Prop :=
  ∃ f, FileAt helpers f p

theorem file_iff : File helpers p ↔ Passed helpers p := by
  constructor
  · rintro ⟨_,eq,t,ran⟩;exact ⟨eq,t,script_sound ran⟩
  · rintro ⟨eq,t,ok⟩
    obtain ⟨f,ran⟩ := script_iff.mpr ok
    exact ⟨f,eq,t,ran⟩

theorem accept_iff : p.accept helpers = true ↔ FileAt helpers 0 p := by
  rw [Program.accept,Bool.and_eq_true_iff,decide_eq_true_eq,FileAt]
  apply and_congr_right;intro _
  constructor
  · intro present
    cases hit : p.run with
    | none => rw [hit] at present;cases present
    | some t => exact ⟨_,program_iff.mp hit⟩
  · rintro ⟨_,ran⟩;rw [program_iff.mpr ran];rfl

def PassAt (helpers : Bool) (fuel : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedConstructor.lexAll strict effective ts ∧
    KeyedConstructor.parse ts = some p ∧ FileAt helpers fuel p

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedConstructor.lexAll strict effective ts ∧
    KeyedConstructor.parse ts = some p ∧ File helpers p

theorem pass_iff {src : String} : Pass helpers strict src ↔ KeyedConstructor.Pass helpers strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem admitted {src : String} (ok : PassAt helpers fuel strict src) :
    Pass helpers strict src := by
  obtain ⟨ts,p,lex,read,ran⟩ := ok
  exact ⟨ts,p,lex,read,fuel,ran⟩

theorem passBothAt {src header body : String} {ts : KeyedConstructor.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedConstructor.lexAll body = .ok ts) (read : KeyedConstructor.parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) :
    PassAt helpers 0 mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedConstructor.lexAll bind comment lex mode,read,accept_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : KeyedConstructor.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedConstructor.lexAll body = .ok ts) (read : KeyedConstructor.parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) :
    Pass helpers mode (script mode src) :=
  admitted (passBothAt bind comment lex read checked mode)

end JsProof.Test262.KeyedConstructorComposition
