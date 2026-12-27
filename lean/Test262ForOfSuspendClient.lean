import Test262ForOfSuspendMarks

/-!
The client enumerates all next calls and all counter observations.
A successful Script must reach the first done result exactly. No
truncated history or redundant post-completion call counts as success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
structure Probe where
  expected : Nat
  message : Text
  deriving DecidableEq, Lean.ToExpr

structure Request where
  i : Probe
  j : Probe
  k : Probe
  l : Option Probe
  deriving DecidableEq, Lean.ToExpr

def Probe.agrees (n : Nat) (p : Probe) := sameNat n p.expected

def Request.agrees (s : State) (q : Request) : Bool :=
  q.i.agrees s.marks.i && q.j.agrees s.marks.j && q.k.agrees s.marks.k &&
    match q.l with
    | none => true
    | some probe => probe.agrees s.marks.l

structure Client where
  code : Code
  requests : List Request
  deriving DecidableEq, Lean.ToExpr

abbrev Reply := Pull × State

def drive (p : Code) : Nat → State → List Reply
  | 0,_ => []
  | n+1,s =>
    let r := resume p s
    r :: drive p n r.2

def compare : List Request → List Reply → Bool
  | [],[] => true
  | q :: qs,(_,s) :: rest => q.agrees s && compare qs rest
  | _,_ => false

def Client.eval (c : Client) : Option (List Reply) :=
  some (drive c.code c.requests.length c.code.start)

def Client.valid (c : Client) (replies : List Reply) :=
  decide (c.requests.length = (remaining c.code c.code.start.status).length+1) &&
    compare c.requests replies

inductive History (p : Code) : State → List Request → List Reply → Prop
  | done : History p s [] []
  | more : resume p s = (out,t) → Request.agrees t q = true → History p t qs replies →
      History p s (q :: qs) ((out,t) :: replies)

variable {p : Code} {s : State} {qs : List Request} {replies : List Reply}

theorem histories :
    drive p qs.length s = replies ∧ compare qs replies = true ↔
    History p s qs replies := by
  constructor
  · rintro ⟨rfl,ok⟩
    induction qs generalizing s with
    | nil => exact .done
    | cons q qs ih =>
      change q.agrees (resume p s).2 &&
        compare qs (drive p qs.length (resume p s).2) = true at ok
      rw [Bool.and_eq_true] at ok
      exact .more rfl ok.1 (ih ok.2)
  · intro h
    induction h with
    | done => exact ⟨rfl,rfl⟩
    | more step test _ ih =>
      constructor
      · rw [List.length,drive,step]
        dsimp only
        rw [ih.1]
      · rw [compare,test,ih.2]
        rfl

theorem History.marked (h : History p s qs replies) (valid : Valid p s) :
    ∀ r ∈ replies, Valid p r.2 := by
  induction h with
  | done => intro _ mem; cases mem
  | more step _ _ ih =>
    intro r mem
    have next := preserved valid
    rw [step] at next
    cases mem with
    | head => exact next
    | tail _ m => exact ih next _ m

/-- The exact-length prefix ends at the first done result. The list of
prior replies contains only yields, in their actual order. -/
theorem replies_exact (p : Code) (s : State) (n : Nat)
    (count : n = (remaining p s.status).length+1) :
    ∃ earlier last, drive p n s = earlier ++ [(.done,last)] ∧
      earlier.map Prod.fst = (remaining p s.status).map Pull.item ∧
      last.status = .completed ∧ resume p last = (.done,last) := by
  induction n generalizing s with
  | zero => cases count
  | succ n ih =>
    have progress := advances p s
    rw [drive]
    cases step : resume p s with
    | mk out t =>
      rw [step] at progress
      cases out with
      | failed => cases progress
      | done =>
        obtain ⟨empty,done⟩ := progress
        rw [empty] at count ⊢
        cases count
        exact ⟨[],t,rfl,rfl,done,by rw [resume,done]⟩
      | item x =>
        change remaining p s.status = x :: remaining p t.status at progress
        rw [progress,List.length] at count
        obtain ⟨ys,last,rest,values,done,stable⟩ := ih t (Nat.succ.inj count)
        refine ⟨(.item x,t) :: ys,last,?_,?_,done,stable⟩
        · dsimp only
          rw [rest]
          rfl
        · rw [List.map_cons,values,progress,List.map_cons]

theorem all_observed {c : Client} {out} (ran : c.eval = some out)
    (ok : c.valid out = true) :
    History c.code c.code.start c.requests out ∧
    ∃ earlier last, out = earlier ++ [(.done,last)] ∧
      earlier.map Prod.fst = (emit c.code c.code.values).map Pull.item ∧
      last.status = .completed ∧ last.marks = expected c.code ∧
      resume c.code last = (.done,last) := by
  cases ran
  rw [Client.valid,Bool.and_eq_true] at ok
  have history : History c.code c.code.start c.requests
      (drive c.code c.requests.length c.code.start) := histories.mp ⟨rfl,ok.2⟩
  obtain ⟨ys,last,split,values,done,stable⟩ :=
    replies_exact c.code c.code.start c.requests.length (of_decide_eq_true ok.1)
  have member : (Pull.done,last) ∈ drive c.code c.requests.length c.code.start := by
    rw [split]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have good := history.marked (initial _) _ member
  change Valid c.code last at good
  rw [Valid,done] at good
  exact ⟨history,ys,last,split,values,done,good,stable⟩

end JsProof.Test262.ForOf.Suspend
