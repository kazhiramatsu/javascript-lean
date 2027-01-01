import FlowKeyedBrandCommand

/-!
Use an initially empty declaration environment. The initial and
final environments are kept in every intermediate trace, so a later
claim can refer to an earlier declaration or saved getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedBrandComposition
open Values Objects Flow.Linear KeyedBrand
open Keyed (Method Slots slot)
open GeneratorMeta (V num)
open KeyedGate (Trace invoke)
variable {s t : Env} {k : Brand} {item : Item} {c : Claim} {x : Command}
  {xs ys : List Command} {p : KeyedBrand.Program} {strict : Bool}


def scriptPlan (xs : List Command) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem script_iff : Trace (scriptPlan xs) s () t ↔ KeyedBrand.Steps s xs t := by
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

theorem unique {u : Env} (a : Trace (scriptPlan xs) s () t)
    (b : Trace (scriptPlan xs) s () u) : t = u := KeyedSchedule.unique a b

def File (p : KeyedBrand.Program) := ∃ t, Trace (scriptPlan p.body) {} () t

theorem file_iff : File p ↔ KeyedBrand.Passed p :=
  exists_congr fun _ => script_iff

theorem check_iff : p.both = true ↔ File p :=
  KeyedBrand.check_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedBrand.lexAll strict effective ts ∧ KeyedBrand.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ KeyedBrand.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedBrand.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedBrand.lexAll body = .ok ts) (read : KeyedBrand.parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedBrand.lexAll bind comment lex mode,read,check_iff.mp checked⟩

end JsProof.Test262.KeyedBrandComposition
