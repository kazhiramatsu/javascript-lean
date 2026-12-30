import Test262SmTargetArgsTrace

/-!
Closed, repeated comparison scripts. The executable criterion corresponds to successful execution in both strictness modes and a final returned receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetArgs
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead current function step Active Rounds)
open Assign (indexKey lengthKey)
open Arguments (visible atIndex)

def batch : List Row → Bool
  | [] => true
  | r::rs => r.accept && batch rs

inductive Batch (strict : Bool) (x : String) (v : V) : List Row → Store → Store → Prop
  | empty : Batch strict x v [] h h
  | more : Trace strict x v r h t → Active t → Batch strict x v rs t u → Batch strict x v (r::rs) h u

theorem batch_iff {strict x v rs h} (ready : Active h) :
    batch rs = true ↔ ∃ t, Batch strict x v rs h t := by
  induction rs generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.empty⟩,fun _ => rfl⟩
  | cons r rs ih =>
    rw [batch,Bool.and_eq_true_iff,trace_iff (strict:=strict) (x:=x) (v:=v) ready]
    constructor
    · rintro ⟨⟨t,trace,active⟩,tail⟩
      obtain ⟨u,rest⟩ := (ih active).mp tail
      exact ⟨u,.more trace active rest⟩
    · rintro ⟨_,ran⟩
      cases ran with
      | more trace active rest => exact ⟨⟨_,trace,active⟩,(ih active).mpr ⟨_,rest⟩⟩

def allocations : List Row → Nat
  | [] => 0
  | r::rs => r.count + allocations rs

theorem Batch.count {strict x v rs h t} (done : Batch strict x v rs h t) :
    t.nodes.length = h.nodes.length + allocations rs := by
  induction done with
  | empty => rfl
  | more trace _ _ ih => rw [ih,trace.count,Nat.add_assoc,allocations]

theorem Batch.last {strict x v rs h t} (done : Batch strict x v rs h t)
    (present : rs ≠ []) :
    ∃ old : Store, old.node old.nodes.length = none ∧ t.node old.nodes.length = some SmTargetCall.cell ∧
      SmTargetCall.result true old = .object old.nodes.length ∧ old.nodes.length + 1 = t.nodes.length := by
  induction done with
  | empty => exact False.elim (present rfl)
  | @more row h mid tail u trace active rest ih =>
    cases tail with
    | nil =>
      cases rest
      obtain ⟨i,old,_,done⟩ := trace.steps.last trace.positive
      obtain ⟨a,b,c⟩ := done.entry.allocated
      exact ⟨_,a,b,c,done.entry.preserves.2.2.symm⟩
    | cons => exact ih (fun valid => nomatch valid)

def approved (p : Program) := !p.rows.isEmpty && batch p.rows

def Runs (p : Program) :=
  p.rows ≠ [] ∧ ∀ strict, ∃ t, Batch strict p.formal (num p.assigned) p.rows (SmTargetCall.base p.name 1) t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff]
  have present : (!p.rows.isEmpty) = true ↔ p.rows ≠ [] := by
    cases p.rows with
    | nil => exact ⟨(fun h => nomatch h),fun ne => False.elim (ne rfl)⟩
    | cons => exact ⟨(fun _ h => nomatch h),fun _ => rfl⟩
  rw [present]
  exact ⟨fun h => ⟨h.1,fun _ => (batch_iff (SmTargetCall.active ..)).mp h.2⟩,
    fun h => ⟨h.1,(batch_iff (SmTargetCall.active ..)).mpr (h.2 false)⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTargetArgs
