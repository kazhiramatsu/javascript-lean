import FlowClassStringTagCall

/-! One fresh parse site per example. A successful trace preserves validity and proves freshness at the next site without assuming either as a postcondition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawTag.TagFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine fetch insist Cell expectTrue Confirms)
open TemplateValues (Literal)
open TemplateValues
open PrimitiveHome (key)

def compile (n : Nat) : Program → Code Template.State Unit
  | [] => .done ()
  | x::xs => (callPlan n x).bind fun _ => compile (n+1) xs

theorem run_iff {w n xs t} (valid : Ready w n) :
    Runs machine (compile n xs) w () t ↔ Ran w n xs t ∧ Ready t (n + xs.length) := by
  induction xs generalizing w n with
  | nil =>
    constructor
    · intro run;cases run;exact ⟨.done,valid⟩
    rintro ⟨done,_⟩
    cases done
    exact .done
  | cons x xs ih =>
    rw [compile,Runs.bind_iff,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    constructor
    · rintro ⟨_,s,one,rest⟩
      have hit := (call_iff valid).mp one
      obtain ⟨next,last⟩ := (ih (after valid hit)).mp rest
      exact ⟨.more hit next,last⟩
    rintro ⟨all,last⟩
    cases all with
    | more hit next =>
      exact ⟨_,_,(call_iff valid).mpr hit,(ih (after valid hit)).mpr ⟨next,last⟩⟩

def Trace (n : Nat) (p : Program) (w u : Template.State) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile n p) w)
    (Flow.VM.start (.done ()) u)

theorem append {n xs ys w t} :
    Trace n (xs ++ ys) w t ↔ ∃ s, Trace n xs w s ∧ Trace (n + xs.length) ys s t := by
  induction xs generalizing n w with
  | nil =>
    constructor
    · exact fun done => ⟨w,Flow.VM.execution_iff.mpr .done,done⟩
    rintro ⟨_,empty,later⟩
    cases Flow.VM.execution_iff.mp empty
    exact later
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    constructor
    · intro all
      obtain ⟨_,s,one,later⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp all)
      obtain ⟨u,middle,tail⟩ := ih.mp (Flow.VM.execution_iff.mpr later)
      exact ⟨u,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨_,s,one,Flow.VM.execution_iff.mp middle⟩),tail⟩
    rintro ⟨u,first,last⟩
    obtain ⟨_,s,one,middle⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp first)
    exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,s,one,Flow.VM.execution_iff.mp
      (ih.mpr ⟨u,Flow.VM.execution_iff.mpr middle,last⟩)⟩)

def Complete (p : Program) := ∃ t, Trace 0 p start t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  have iff (t) := (Flow.VM.execution_iff.trans (run_iff (xs := p) (t := t) ready))
  constructor
  · rintro ⟨t,run⟩
    have done := (iff t).mp run
    rw [Nat.zero_add] at done
    exact ⟨t,done⟩
  rintro ⟨t,result⟩
  exact ⟨t,(iff t).mpr (by rw [Nat.zero_add];exact result)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringRawTag.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,w⟩ => ⟨ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨ts,p,l,r,w⟩ => ⟨ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringRawTag.TagFlow
