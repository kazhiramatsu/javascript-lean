import FlowTemporalStringOptionIssue

/-!
A source-directed specialization for the positive checker. It does
not take the static output, the receiver, object IDs or any intermediate
or final world as arguments. It is an executor, not a replacement for
the lexical and arithmetic admission checks of the verified profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

def issue (p : TemporalStringOption.Program) : Option TemporalStringOption.Output :=
  match TemporalRound.prepare p.input,Rounding.readMode p.spelling,p.unitValue with
  | some a,some m,some u => produce p m u a p.test
  | _,_,_ => none

theorem issued (ok : check p = true) :
    ∃ out m u a arg, issue p = some out ∧ Checked p m u a arg out := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨admitted,order⟩,go⟩ := ok
  cases init : TemporalRound.prepare p.input <;> rw [init] at go
  · cases go
  cases mode : Rounding.readMode p.spelling <;> rw [mode] at go
  · cases go
  cases unit : p.unitValue <;> rw [unit] at go
  · cases go
  obtain ⟨spell,test⟩ := Bool.and_eq_true_iff.mp go
  obtain ⟨out,start,arg,result,computation⟩ := production (TemporalRound.converted init) test
  refine ⟨out,_,_,start,arg,?_,TemporalBuiltin.listed admitted,CoerceOption.valid order,
    mode,of_decide_eq_true spell,unit,computation⟩
  rw [issue,init,mode,unit]
  exact result

def scriptPlan (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : TemporalStringOption.Program) : Code S (Point × Option Point) :=
  match issue p with
  | some out => compile strict r e p out
  | none => .blocked "missing string option arithmetic"

def execute (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : TemporalStringOption.Program) (w : World S) :=
  TemporalPlans.evaluate (scriptPlan strict r e p) w

theorem source_iff (known : issue p = some out) (cert : Checked p m u a arg out)
    (clean : Clear r w) :
    execute strict r e p w = some ((a,arg),z) ↔ Executed strict r e p m u a arg out w z := by
  rw [execute,scriptPlan,known]
  exact TemporalPlans.computed.symm.trans (execution_iff clean cert)

theorem canonical (strict : Bool) (ok : check p = true) (g : Global r e p.site w)
    (clean : Clear r w) :
    ∃ out m u a arg z, issue p = some out ∧ Checked p m u a arg out ∧
      execute strict r e p w = some ((a,arg),z) ∧
      TemporalWorld.Trace (scriptPlan strict r e p) w (a,arg) z ∧
      Executed strict r e p m u a arg out w z ∧ z.symbol = w.symbol + 1 := by
  obtain ⟨_,_,_,_,_,known,h⟩ := issued ok
  obtain ⟨_,run⟩ := constructed strict g clean h
  have result := (execution_iff clean h).mp run
  have outcome := (source_iff known h clean).mpr result
  exact ⟨_,_,_,_,_,_,known,h,outcome,TemporalPlans.computed.mpr outcome,result,
    (projection clean h result).2.2⟩

theorem unique (clean : Clear r w) (h : Checked p m u a arg out)
    (one : Executed strict r e p m u a arg out w t)
    (two : Executed strict r e p m u a arg out w z) : t = z :=
  (TemporalWorld.unique ((execution_iff clean h).mpr one) ((execution_iff clean h).mpr two)).2

end JsProof.Test262.TemporalStringOptionComposition
