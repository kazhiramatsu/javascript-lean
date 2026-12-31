import Test262SmTypedSealAction

/-!
Adjacent calls see the same heap, even after assert.throws. Fresh exceptions survive replacing the array binding. The trace quantifies over arbitrary byte contents in every view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

open SmTypedFixed (Created)
open GeneratorMeta (unpack repack)

def catches : Command → Bool
  | .refuse _ | .newKey => true
  | _ => false

def move (c : Command) (h : World) := if catches c then next .typeError h else h

def Handled (c : Command) (h : World) :=
  if catches c then Checked .typeError h (move c h) else move c h = h

theorem moves (c : Command) (ready : Ready h) : Handled c h ∧ Ready (move c h) := by
  unfold Handled move
  split
  · exact ⟨ready.checked _,ready.after _⟩
  · exact ⟨rfl,ready⟩

def eval (n : Nat) : List Command → Phase → Option Phase
  | [],s => some s
  | c :: cs,s => c.step n s >>= eval n cs

inductive Trace (n : Nat) : List Command → Phase → World → Phase → World → Prop
  | done : Trace n [] s h s h
  | cons : (∀ little bytes, Effect (snap false n little bytes) s c u) →
      Handled c h → Trace n cs u (move c h) t k → Trace n (c :: cs) s h t k

theorem trace_iff {n cs s h t} (made : Created false n) (ready : Ready h) :
    eval n cs s = some t ↔ ∃ k, Trace n cs s h t k ∧ Ready k := by
  induction cs generalizing h s with
  | nil =>
    constructor
    · intro ok; cases ok; exact ⟨_,.done,ready⟩
    · rintro ⟨_,trace,_⟩;cases trace;rfl
  | cons c cs ih =>
    rw [eval]
    have ⟨handled,after⟩ := moves c ready
    have steps : ∀ little bytes u, c.step n s = some u ↔
        Effect (snap false n little bytes) s c u := by
      intro le mem u
      have eq : count (snap false n le mem) = n := made.length le mem
      rw [← action_iff rfl (made.fixed le mem),eq]
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := unpack ok
      obtain ⟨k,trace,safe⟩ := (ih after).mp rest
      exact ⟨k,.cons (fun le mem => (steps le mem _).mp first) handled trace,safe⟩
    · rintro ⟨k,trace,safe⟩
      cases trace with
      | cons run _ rest =>
        exact repack ((steps true _ _).mpr (run true (fun _ _ => 0))) ((ih after).mpr ⟨k,rest,safe⟩)

def errors (cs : List Command) := (cs.filter catches).length

theorem Trace.fresh {n cs s h t k} (tr : Trace n cs s h t k) :
    k.nodes.length = h.nodes.length + errors cs := by
  induction tr with
  | done => rfl
  | @cons s c u h cs t k _ caught _ ih =>
    rw [ih,errors,errors,List.filter_cons]
    unfold Handled at caught
    by_cases yes : catches c = true
    · rw [ite_eq_left yes] at caught ⊢
      rw [caught.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    · rw [ite_eq_right yes] at caught ⊢
      rw [caught]

structure Block where
  length : Nat
  code : List Command
  deriving Lean.ToExpr

def Block.valid (b : Block) :=
  SmTypedFixed.startOK false b.length && (eval b.length b.code start).isSome

structure Block.Runs (b : Block) (h k : World) : Prop where
  setup : Created false b.length
  heap : store start = view .int32
  trace : ∃ t, Trace b.length b.code start h t k

theorem block_iff (b : Block) (ready : Ready h) :
    b.valid = true ↔ ∃ k, b.Runs h k ∧ Ready k := by
  rw [Block.valid,Bool.and_eq_true,SmTypedFixed.start_iff]
  constructor
  · rintro ⟨made,done⟩
    cases eq : eval b.length b.code start with
    | none => rw [eq] at done; cases done
    | some t =>
      obtain ⟨k,tr,endOk⟩ := (trace_iff made ready).mp eq
      exact ⟨k,⟨made,initial,t,tr⟩,endOk⟩
  · rintro ⟨k,run,ok⟩
    obtain ⟨t,tr⟩ := run.trace
    exact ⟨run.setup,by rw [(trace_iff run.setup ready).mpr ⟨k,tr,ok⟩];rfl⟩

end JsProof.Test262.SmTypedSeal
