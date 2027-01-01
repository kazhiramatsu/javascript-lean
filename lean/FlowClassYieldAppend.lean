import FlowClassYieldTest

/-! A prefix of assertion suspensions can be executed independently.
    At a cut the first prefix yields the heap for the remaining work.
    Only the terminal segment produces the done result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.YieldFlow
open Values Objects YieldKeys
open WithComputed (State Stage Item Assertion Subject)
open ComputedFlow (Queue ScriptStep)
open Flow (Runs)

variable {s t : State} {out : Outputs} {xs ys : List Assertion}
  {ns ms : List Nat} {finish : Task Outputs}

theorem scan_cons {a : Assertion} {n : Nat} :
    Runs machine (scan finish (a::xs) (n::ns)) s out t ↔ usesIndex a = true ∧
      ∃ u tail, Runs ComputedFlow.machine (ComputedFlow.assertion a) s () u ∧
        Runs machine (scan finish xs ns) u tail t ∧ out = pause n::tail := by
  rw [scan,offer_iff]
  constructor
  · rintro ⟨_,next,rfl⟩
    split at next
    · rename_i valid
      obtain ⟨⟨⟩,_,hit,rest⟩ := lifted_bind.mp next
      exact ⟨valid,_,_,hit,rest,rfl⟩
    · cases next
  · rintro ⟨valid,_,tail,hit,rest,rfl⟩
    rw [ite_eq_left valid]
    exact ⟨tail,lifted_bind.mpr ⟨(),_,hit,rest⟩,rfl⟩

def segment := scan (.done [])

theorem appended (len : xs.length = ns.length) :
    Runs machine (scan finish (xs ++ ys) (ns ++ ms)) s out t ↔
      ∃ mid first last, Runs machine (segment xs ns) s first mid ∧
        Runs machine (scan finish ys ms) mid last t ∧ out = first ++ last := by
  unfold segment
  induction xs generalizing s ns out with
  | nil =>
    cases ns with
    | cons => cases len
    | nil =>
      constructor
      · intro ran; exact ⟨s,[],out,.done,ran,rfl⟩
      · rintro ⟨_,_,_,empty,ran,rfl⟩; cases empty; exact ran
  | cons a xs ih =>
    cases ns with
    | nil => cases len
    | cons n ns =>
      rw [List.cons_append,List.cons_append,scan_cons]
      constructor
      · rintro ⟨index,_,_,hit,rest,rfl⟩
        obtain ⟨mid,first,last,pre,post,rfl⟩ := (ih (Nat.succ.inj len)).mp rest
        exact ⟨mid,pause n::first,last,scan_cons.mpr ⟨index,_,_,hit,pre,rfl⟩,post,rfl⟩
      · rintro ⟨mid,_,last,pre,post,rfl⟩
        obtain ⟨index,u,first,hit,rest,rfl⟩ := scan_cons.mp pre
        exact ⟨index,u,first ++ last,hit,(ih (Nat.succ.inj len)).mpr
          ⟨mid,first,last,rest,post,rfl⟩,rfl⟩

def Evaluates (op : Task Outputs) (s : State) (out : Outputs) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start op s) (Flow.VM.start (.done out) t)

theorem append_iff (len : xs.length = ns.length) :
    Evaluates (testing (xs ++ ys) (ns ++ ms)) s out t ↔
      ∃ mid first last, Evaluates (segment xs ns) s first mid ∧
        Evaluates (testing ys ms) mid last t ∧ out = first ++ last := by
  rw [Evaluates,Flow.VM.execution_iff,appended len]
  constructor
  · rintro ⟨_,_,_,a,b,eq⟩
    exact ⟨_,_,_,Flow.VM.execution_iff.mpr a,Flow.VM.execution_iff.mpr b,eq⟩
  · rintro ⟨_,_,_,a,b,eq⟩
    exact ⟨_,_,_,Flow.VM.execution_iff.mp a,Flow.VM.execution_iff.mp b,eq⟩

end JsProof.Test262.Classes.YieldFlow
