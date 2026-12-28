import Test262TemporalMonthExpected

/-!
The inner counter is an existing Script var. Its initializer assigns
one at the start of each row. Check the length read both on entry to
every executed body and on the terminal failed comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open TemporalYear (Same same)
open ArrayCallback (indexValue)
open GeneratorMeta (key)
open TopLevel (Env globalWrite)
open CountedLoop (Finished Runs value)
variable {S : Type} {w u t : World S} {r : Realm} {p : Program}
  {row : Row} {id : Option ObjectId} {strict : Bool}

def Invariant (r : Realm) (p : Program) (row : Row) (id : Option ObjectId)
    (start w : World S) :=
  Live r p w ∧ Bound r p row w id ∧ start.extendsHeap w

structure Body (strict : Bool) (r : Realm) (p : Program) (row : Row)
    (id : Option ObjectId) (m : Nat) (w t : World S) : Prop where
  guardRead : Length r p row w id
  executes : ∃ i n b, Construct strict r p row.year m n w i t ∧
    TemporalBuiltin.Bound strict "date" i ∧ ResultAt r p t i n ∧
    Evaluated p row t m b id ∧ Message r p t i row.year m ∧ Same (indexValue n) (indexValue b)

def step (p : Program) (row : Row) (m : Nat) :=
  decide (1 ≤ m ∧ m < p.stop row) && p.test row m

theorem closed (strict : Bool) (r : Realm) (id : Option ObjectId) (w : World S)
    (ok : Bounds p) (range : p.range row) :
    CountedLoop.Closed (Invariant r p row id w) (step p row) (Body strict r p row id) := by
  rintro m u small cond ⟨live,here,before⟩
  rw [step,Bool.and_eq_true,decide_eq_true_eq,one] at cond
  obtain ⟨⟨lo,hi⟩,valid,n,hit,pos,days⟩ := cond
  obtain ⟨i,t,made⟩ := construct strict live range.1.1 lo
    (Nat.le_trans (Nat.le_succ m) small) valid days pos
  have keep := here.keep made.preserved
  have rhs := evaluate ok range.1 keep lo (Nat.lt_of_lt_of_le hi range.2.2) hit
  exact ⟨t,⟨length ok.1 here,i,n,n,made,TemporalBuiltin.bound _ _ _,result_at live made,
    rhs,message live made,same (.num n)⟩,live.keep made.preserved,keep,
    World.append before made.preserved⟩

def Inner (strict : Bool) (r : Realm) (p : Program) (row : Row) (id : Option ObjectId)
    (env : Env) (w : World S) (out : Env) (t : World S) :=
  let k := key "month"
  let first := globalWrite env k (value 1)
  env.assign (.script strict) k (value 1) = some first ∧
  Runs strict k (p.stop row) (Body strict r p row id) 1 first w out t ∧
  Finished env k strict (p.stop row) out ∧ Length r p row t id ∧ w.extendsHeap t

theorem inner (strict : Bool) (live : Live r p w) (ok : Bounds p)
    (range : p.range row) (every : All p row) (bound : Bound r p row w id)
    {env : Env} (missing : TopLevel.find (key "month") env.locals = none)
    {old} (varAt : env.target.own (key "month") = some (TopLevel.varProperty old)) :
    ∃ out t, Inner strict r p row id env w out t := by
  have start := Nat.le_of_lt range.2.1
  have eq := Nat.add_sub_of_le start
  have checks : CountedLoop.checks (step p row) 1 (p.stop row-1) = true := by
    rw [CountedLoop.checks_iff,eq]
    intro m lo hi
    rw [step,Bool.and_eq_true,decide_eq_true_eq,one]
    exact ⟨⟨lo,hi⟩,every m lo hi⟩
  have size := Nat.le_trans range.2.2 (by decide : 14 ≤ 2^53)
  obtain ⟨out,t,steps,fin,_,last,keep⟩ := CountedLoop.loop (closed strict r id w ok range)
    strict checks eq size missing ⟨live,bound,w.unchanged⟩
  refine ⟨out,t,?_,steps,fin,length ok.1 last,keep⟩
  change env.assign (.script strict) (key "month") (value 1) = _
  simp only [Env.assign,missing,varAt,TopLevel.varProperty]
  rfl

end JsProof.Test262.TemporalMonth
