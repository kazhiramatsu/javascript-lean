import FlowCallbackStatements
import FlowMachine

/-!
Whole files over the existing callback script profiles. The certified
run starts after declaration instantiation and reaches the same final
heap by individual transitions of the Flow stack machine.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.CallbackComposition
open CallbackScripts (Table Realm Statement)
open Flow (Runs)
open Flow.Callback.Profile (machine Performs)

def sequence (fs : Table) : List Statement → Program Unit
  | [] => .done ()
  | s :: tail => (statement fs s).bind fun _ => sequence fs tail

variable {fs : Table} {h t : Realm} {ss : List Statement}

theorem sequence_exact (fs : Table) (h : Realm) (ss : List Statement) :
    Performs (CallbackScripts.ops fs) h (sequence fs ss) (CallbackScripts.execute fs h ss) := by
  induction ss generalizing h with
  | nil => exact .pure
  | cons s tail ih =>
    rw [sequence,CallbackScripts.execute]
    exact (exact_step s).thenDo ih

theorem sequence_iff (log) :
    (∃ seen, Runs (machine (CallbackScripts.ops fs)) (sequence fs ss) ⟨h,log⟩ () ⟨t,seen⟩) ↔
      CallbackScripts.Sequence fs h ss t :=
  (sequence_exact fs h ss log t).trans (CallbackScripts.execute_iff _ _ _ _)

def Evaluates (fs : Table) (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  ∃ events, Flow.VM.Trace (machine (CallbackScripts.ops fs)).expand
    (Flow.VM.start (sequence fs ss) ⟨h,[]⟩)
    (Flow.VM.start (.done ()) ⟨t,events⟩)

theorem evaluates_iff :
    Evaluates fs h ss t ↔ CallbackScripts.Sequence fs h ss t := by
  rw [← sequence_iff []]
  constructor
  · rintro ⟨events,path⟩
    exact ⟨events,Flow.VM.execution_iff.mp path⟩
  · rintro ⟨events,ran⟩
    exact ⟨events,Flow.VM.execution_iff.mpr ran⟩

theorem final_heap_iff :
    Evaluates fs h ss t ↔ CallbackScripts.execute fs h ss = some t :=
  evaluates_iff.trans (CallbackScripts.execute_iff _ _ _ _).symm

/-- A client can append another statement sequence with the intermediate
heap and the same function table. -/
theorem append {u : Realm} {xs ys : List Statement}
    (left : Evaluates fs h xs t) (right : Evaluates fs t ys u) :
    Evaluates fs h (xs ++ ys) u := by
  have a := evaluates_iff.mp left
  have b := evaluates_iff.mp right
  clear left right
  apply evaluates_iff.mpr
  induction a with
  | done => exact b
  | next first _ ih => exact .next first (ih b)

theorem split {xs ys : List Statement} (run : Evaluates fs h (xs ++ ys) t) :
    ∃ u, Evaluates fs h xs u ∧ Evaluates fs u ys t := by
  induction xs generalizing h with
  | nil => exact ⟨h,evaluates_iff.mpr .done,run⟩
  | cons x xs ih =>
    cases evaluates_iff.mp run with
    | next first rest =>
      obtain ⟨u,left,right⟩ := ih (evaluates_iff.mpr rest)
      exact ⟨u,evaluates_iff.mpr (.next first (evaluates_iff.mp left)),right⟩

theorem unique {t' : Realm} (one : Evaluates fs h ss t) (two : Evaluates fs h ss t') : t = t' :=
  (evaluates_iff.mp one).deterministic (evaluates_iff.mp two)

def Complete (ss : List Statement) : Prop :=
  ss.any CallbackScripts.usesCallback = true ∧ ss.any CallbackScripts.asserts = true ∧
    ∃ fs h t, CallbackScripts.hoist ss = some (fs,h) ∧ Evaluates fs h ss t

theorem complete_iff : Complete ss ↔ CallbackScripts.Completes ss := by
  constructor
  · rintro ⟨used,tested,f,s,t,start,ran⟩
    exact ⟨used,tested,f,s,t,start,evaluates_iff.mp ran⟩
  · rintro ⟨used,tested,f,s,t,start,ran⟩
    exact ⟨used,tested,f,s,t,start,evaluates_iff.mpr ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts ss, LexedWith CallbackScripts.lexAll strict src ts ∧
    CallbackScripts.parse ts = some ss ∧ ss ≠ [] ∧ Complete ss

theorem pass_iff {strict : Bool} {src : String} :
    Pass strict src ↔ CallbackScripts.Pass strict src := by
  constructor
  · rintro ⟨ts,xs,lex,read,ne,ok⟩
    exact ⟨ts,xs,lex,read,ne,complete_iff.mp ok⟩
  · rintro ⟨ts,xs,lex,read,ne,ok⟩
    exact ⟨ts,xs,lex,read,ne,complete_iff.mpr ok⟩

end JsProof.Test262.CallbackComposition
