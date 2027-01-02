import FlowKeyedGroupRun

/-!
Script traces split after any exercise. Zero extra ticks give exactly
the bounded checker, whereas existential extra ticks correspond to
the existing declarative pass. The strict-only callback profile keeps
its effective-source restriction and never loads compareArray.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


def scriptPlan (fuel : Nat) := KeyedSchedule.schedule (exercise fuel)

theorem append :
    Trace (scriptPlan fuel (xs ++ ys)) () () () ↔
      Trace (scriptPlan fuel xs) () () () ∧ Trace (scriptPlan fuel ys) () () () :=
  KeyedSchedule.append.trans ⟨fun ⟨⟨⟩,rest⟩ => rest,fun rest => ⟨(),rest⟩⟩

theorem script_eq (xs : List Exercise) :
    Query.eval (scriptPlan 0 xs) = KeyedGroup.run xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Query.eval ((exercise 0 x).bind fun _ => scriptPlan 0 rest) = _
    rw [Query.bind,exercise_eq,KeyedGroup.run,ih]

theorem script_sound (ok : Trace (scriptPlan fuel xs) () () ()) :
    ∀ x, x ∈ xs → Satisfied x := by
  induction xs with
  | nil => intro _ no;cases no
  | cons x rest ih =>
    change Trace ((exercise fuel x).bind fun _ => scriptPlan fuel rest) () () () at ok
    obtain ⟨⟨⟩,⟨⟩,first,more⟩ := KeyedSchedule.joined.mp ok
    intro a mem
    cases mem with
    | head => exact exercise_sound first
    | tail _ yes => exact ih more a yes

theorem script_complete (ok : ∀ x, x ∈ xs → Satisfied x) :
    Enough fun n => Trace (scriptPlan n xs) () () () := by
  induction xs with
  | nil => exact Enough.pure (KeyedSchedule.finish.mpr ⟨rfl,rfl⟩)
  | cons x rest ih =>
    have tail := ih fun a mem => ok a (.tail _ mem)
    apply ((exercise_complete (ok x (.head _))).combine tail).map
    intro n both
    change Trace ((exercise n x).bind fun _ => scriptPlan n rest) () () ()
    exact KeyedSchedule.joined.mpr ⟨(),(),both.1,both.2⟩

theorem script_iff :
    (∃ n, Trace (scriptPlan n xs) () () ()) ↔ ∀ x, x ∈ xs → Satisfied x :=
  ⟨fun ⟨_,ran⟩ => script_sound ran,fun ok => (script_complete ok).once⟩

def FileAt (use : Use) (fuel : Nat) (p : KeyedGroup.Program) : Prop :=
  modeFor p = some use ∧ p.body.isEmpty = false ∧ Trace (scriptPlan fuel p.body) () () ()

def File (use : Use) (p : KeyedGroup.Program) : Prop := ∃ n, FileAt use n p

theorem file_iff : File use p ↔ Passed use p := by
  constructor
  · rintro ⟨_,eq,ne,ran⟩;exact ⟨eq,ne,script_sound ran⟩
  · rintro ⟨eq,ne,ok⟩
    obtain ⟨n,ran⟩ := script_iff.mpr ok
    exact ⟨n,eq,ne,ran⟩

theorem accept_iff : p.accept use = true ↔ FileAt use 0 p := by
  rw [Program.accept,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,
    decide_eq_true_eq,and_assoc,FileAt,Trace,Query.trace,script_eq]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  cases KeyedGroup.run p.body with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some u => cases u;exact ⟨fun _ => rfl,fun _ => rfl⟩

def PassAt (use : Use) (fuel : Nat) (strict : Bool) (effective : String) : Prop :=
  (use = .strictOnly → strict = true) ∧
    ∃ ts p, LexedWith KeyedGroup.lexAll strict effective ts ∧
      KeyedGroup.parse ts = some p ∧ FileAt use fuel p

def Pass (use : Use) (strict : Bool) (effective : String) : Prop :=
  (use = .strictOnly → strict = true) ∧
    ∃ ts p, LexedWith KeyedGroup.lexAll strict effective ts ∧
      KeyedGroup.parse ts = some p ∧ File use p

theorem pass_iff {src : String} : Pass use strict src ↔ KeyedGroup.Pass use strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem admitted {src : String} (ok : PassAt use fuel strict src) : Pass use strict src := by
  obtain ⟨policy,ts,p,lex,parsed,did⟩ := ok
  exact ⟨policy,ts,p,lex,parsed,fuel,did⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (ordinary : use ≠ .strictOnly) (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedGroup.lexAll body = .ok ts) (read : KeyedGroup.parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  admitted (fuel := 0) ⟨fun no => False.elim (ordinary no),ts,p,
    lexedWith KeyedGroup.lexAll bind comment lex mode,read,accept_iff.mp checked⟩

theorem passStrict {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedGroup.lexAll body = .ok ts) (read : KeyedGroup.parse ts = some p)
    (checked : p.strictOnly = true) : Pass .strictOnly true (script true src) :=
  admitted (fuel := 0) ⟨fun _ => rfl,ts,p,lexedWith KeyedGroup.lexAll bind comment lex true,
    read,accept_iff.mp checked⟩

end JsProof.Test262.KeyedGroupComposition
