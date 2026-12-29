import Test262IteratorProposalOrderRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalOrder
open Objects
open Values (Text)
open IteratorTrace (Memory data)
open IteratorMapped (Read)
open IteratorProposalDirect (initial Arguments Invoked invoked accepts)
open IteratorProposalCall (Bound linked)
open IteratorPlan (static_get)
open GeneratorMeta (guarded)

def Entries (h : Memory) (log k : Nat) : List Text → Prop
  | [] => True
  | x::xs => Read h log (Assign.indexKey k) (.primitive (.text x)) ∧ Entries h log (k+1) xs

theorem inspected {h log k xs} (ok : entries h log k xs = true) : Entries h log k xs := by
  induction xs generalizing k with
  | nil => exact True.intro
  | cons _ _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨static_get (of_decide_eq_true head),ih tail⟩

def Performed (h : Memory) (log : ObjectId) (q : Trial) (u : Memory) :=
  Bound h q.args.method ∧
  ∃ a t status, literal h log q.effects = (a,t) ∧
    Invoked (hooks a q.effects) t (.object a.iterator) true q.args (status,u) ∧
    (data u).invalid = false ∧ accepts q.err (status,u) = true ∧
    Read u log Assign.lengthKey (IteratorProposalSequence.value q.expected.length) ∧
    Entries u log 0 q.expected

theorem performed {h log q u} (ok : perform h log q = some u) :
    Performed h log q u := by
  unfold perform at ok
  obtain ⟨_,method,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨status,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,outcome,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨len,items⟩ := Bool.and_eq_true_iff.mp (guarded seen)
  exact ⟨linked (guarded method),_,_,status,rfl,invoked ran,
    of_decide_eq_true (guarded valid),guarded outcome,static_get (of_decide_eq_true len),inspected items⟩

theorem rejected {h a out}
    (ran : Invoked IteratorInputs.context.hooks h (.primitive .null) true a out) :
    out = (.typeError,h) := by
  obtain ⟨actual,_,_,_,started,continued⟩ := ran
  cases started
  generalize Iteration.Proposal.validate (actual.args a.method) = verdict at continued
  cases continued
  rfl

inductive Single (s : State) : Command → State → Prop where
  | reset : IteratorMapped.Literal s.2 [] log t → Single s .reset (some log,t)
  | primitive : Invoked IteratorInputs.context.hooks s.2 (.primitive .null) true args (.typeError,s.2) →
      Single s (.primitive args .typeError) s
  | trial : s.1 = some log → Performed s.2 log q t → Single s (.trial q) (some log,t)

theorem stepped {s c z} (ok : single s c = some z) : Single s c z := by
  cases c <;> rw [single] at ok
  case reset =>
    obtain ⟨⟨log,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .reset (IteratorMapped.allocated made)
  case primitive args err =>
    obtain ⟨⟨status,t⟩,call,ok⟩ := Assign.bind_some_iff.mp ok
    have ran := invoked call
    cases rejected ran
    obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    cases err with
    | typeError => exact .primitive ran
    | rangeError => cases guarded valid
  case trial =>
    obtain ⟨log,found,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,test,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .trial found (performed test)

inductive Runs : State → Program → State → Prop where
  | nil : Runs s [] s
  | cons : Single s q t → Runs t qs u → Runs s (q::qs) u

theorem executed {s p u} (ok : run s p = some u) : Runs s p u := by
  induction p generalizing s with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped one) (ih rest)

def Verified (p : Program) := ∃ t, Runs (none,initial) p t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run (none,initial) p with
  | none => rw [ran] at ok; cases ok
  | some t => exact ⟨_,executed ran⟩

end JsProof.Test262.IteratorProposalOrder
