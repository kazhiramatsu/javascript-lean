import Test262ForOfSuspendSyntax

/-!
Relate each literal-yield transition to the existing finite Cursor
and the source reader. Checked files produce the entire sequence of
values, all snapshots in order, a final completed state and the exact
number of requests up to the first done response.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Suspend
def profile : Profile Client (List Reply) := ⟨read,Client.eval,Client.valid⟩

def delegate (xs : List Scalar) : Cursor := ⟨.suspended,⟨xs,none,false⟩,1,0,0⟩

theorem data_start (p : Code) :
    let cursor := Cursor.start ⟨p.values,none,false⟩
    let step := resume p p.start
    cursor.pull = (.item p.first,delegate p.tail) ∧
    step.2.status = .suspended p.first p.tail p.more := ⟨rfl,rfl⟩

theorem delegate_start (p : Code) (isStar : p.star = true)
    (s : Marks) (events x xs) :
    let g := Cursor.start ⟨p.values,none,false⟩
    let outer := openRound p s events (x :: xs)
    g.pull.1 = outer.1 ∧ g.pull.2 = delegate p.more := by
  change Pull.item p.first = .item p.before ∧ delegate p.tail = delegate p.more
  rw [Code.before,Code.more,isStar]
  exact ⟨rfl,rfl⟩

theorem delegate_resume (p : Code) (s : Marks) (events x xs v inner) :
    let g := delegate (v :: inner)
    let step := resume p ⟨.suspended x xs (v :: inner),s,events⟩
    g.pull.1 = step.1 ∧ g.pull.2 = delegate inner ∧
      step.2.status = .suspended x xs inner ∧ step.2.marks = s :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem delegate_exhausted (p : Code) (s : Marks) (events x y ys) :
    let step := resume p ⟨.suspended x (y :: ys) [],s,events⟩
    (delegate []).pull.1 = .done ∧
      (delegate (y :: ys)).pull = (.item y,delegate ys) ∧
      step.2.status = .suspended y ys p.more ∧
      step.2.marks = (s.leave p.place).enter := ⟨rfl,rfl,rfl,rfl⟩

theorem checked {strict source} (ok : Pass profile strict source) :
    ∃ ts c out, LexedWith lexAll strict source ts ∧ read ts = some c ∧
      History c.code c.code.start c.requests out ∧
      (∀ r ∈ out, Valid c.code r.2) ∧
      (∃ earlier last, out = earlier ++ [(.done,last)] ∧
        earlier.map Prod.fst = (emit c.code c.code.values).map Pull.item ∧
        last.status = .completed ∧ last.marks = expected c.code ∧
        resume c.code last = (.done,last)) ∧
      c.requests.length =
        (if c.code.star then c.code.values.length * c.code.values.length
         else c.code.values.length) + 1 := by
  obtain ⟨ts,c,out,lexed,read,ran,ok⟩ := ok
  obtain ⟨history,finalState⟩ := all_observed (c := c) ran ok
  refine ⟨ts,c,out,lexed,read,history,history.marked (initial _),finalState,?_⟩
  change Client.valid c out = true at ok
  rw [Client.valid,Bool.and_eq_true] at ok
  rw [of_decide_eq_true ok.1]
  cases h : c.code.star with
  | false => rw [direct c.code h]; rfl
  | true => rw [delegated c.code h,ite_eq_left rfl]

end JsProof.Test262.ForOf.Suspend
