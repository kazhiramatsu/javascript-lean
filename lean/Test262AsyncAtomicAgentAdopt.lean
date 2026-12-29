import Test262AsyncAtomicAgentStart

/-!
An async handler returns a still-pending promise. Native assimilation is an additional job. It may precede or follow the first assertion depending on the availability of the first report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

/-- The job is a call to the pristine native then on the promise returned
by the async callback. It subscribes a forwarding pair and owns an
otherwise ignored capability. -/
def adoption : Job := (.adopt,unit)

def adopt (s : Ledger) : Option Ledger := do
  let t ← pop s .adopt unit
  t.subscribe 3 .forward

theorem adopted (ok : Reading s v false) (jobs : s.queue = adoption::rest) :
    ∃ t, adopt s = some t ∧ Reading t v true ∧ t.queue = rest := by
  let u := queue s rest
  let t := u.put 3 (.pending [.forward])
  have inner : u.lookup 3 = some (.pending []) := ok.inner
  have prior : ∀ k, k ≠ 3 → t.lookup k = s.lookup k :=
    fun k ne => u.put_other 3 k _ (Ne.symm ne)
  exact ⟨t,repack (popped jobs) (Async.State.subscribe_pending inner .forward),
    ⟨ok.fresh,(prior 0 (by decide)).trans ok.first,(prior 1 (by decide)).trans ok.outer,
      (prior 2 (by decide)).trans ok.last,u.put_here _ _,
      (prior 4 (by decide)).trans ok.ignored,ok.clean⟩,rfl⟩

def read (s : Ledger) (ready : Bool) (x : Text) (post : List Job) :=
  suspend ready s (.text x) .resume post

def resuming (x : Text) : Job := (.resume,message x)

def present (s : Ledger) (x : Text) := pop s .resume (message x)

theorem read_total (ok : Reading s v bound) (ready : Bool) (x : Text) (post : List Job) :
    ∃ t, read s ready x post = some t ∧ Reading t v bound ∧
      t.queue = order ready s.queue (resuming x) post := by
  obtain ⟨t,run,saved,_,jobs⟩ := suspend_total ready s ok.clean (.text x) .resume post
  exact ⟨t,run,ok.next saved,jobs⟩

theorem read_next (ok : Reading s v bound) (ready : Bool) (x : Text) :
    ∃ t, read s ready x [] = some t ∧ Reading t v bound ∧
      t.queue = s.queue ++ [resuming x] := by
  obtain ⟨t,run,saved,jobs⟩ := read_total ok ready x []
  refine ⟨t,run,saved,?_⟩
  rw [jobs]
  cases ready <;> simp only [order,List.append_nil] <;> rfl

theorem resumed (ok : Reading s v bound) (jobs : s.queue = resuming x :: rest) :
    ∃ t, present s x = some t ∧ Reading t v bound ∧ t.queue = rest :=
  ⟨_,popped jobs,ok.shifted _,rfl⟩

/-- Either order of the first report and the pending assimilation job.
If the first report was ready, the second request starts before then
is consulted. The second actual resumption always follows adoption. -/
inductive Pair (s : Ledger) (x y : Text) (second : Bool) : Bool → Ledger → Prop where
  | ready :
      read s true x [adoption] = some a → a.queue = [resuming x,adoption] →
      present a x = some b → read b second y [] = some c → c.queue = [adoption,resuming y] →
      adopt c = some d → present d y = some t → Pair s x y second true t
  | later :
      read s false x [adoption] = some a → a.queue = [adoption,resuming x] →
      adopt a = some b → present b x = some c → read c second y [] = some d →
      present d y = some t → Pair s x y second false t

theorem paired (start : Started v s) (x y : Text) (first second : Bool) :
    ∃ t, Pair s x y second first t ∧ Reading t v true ∧ t.queue = [] := by
  obtain ⟨a,one,sa,qa⟩ := read_total start.reading first x [adoption]
  rw [start.empty] at qa
  cases first with
  | true =>
    change a.queue = [resuming x,adoption] at qa
    obtain ⟨b,two,sb,qb⟩ := resumed sa qa
    obtain ⟨c,three,sc,qc⟩ := read_next sb second y
    rw [qb] at qc
    change c.queue = [adoption,resuming y] at qc
    obtain ⟨d,four,sd,qd⟩ := adopted sc qc
    obtain ⟨t,five,st,qt⟩ := resumed sd qd
    exact ⟨t,.ready one qa two three qc four five,st,qt⟩
  | false =>
    change a.queue = [adoption,resuming x] at qa
    obtain ⟨b,two,sb,qb⟩ := adopted sa qa
    obtain ⟨c,three,sc,qc⟩ := resumed sb qb
    obtain ⟨d,four,sd,qd⟩ := read_next sc second y
    rw [qc] at qd
    change d.queue = [resuming y] at qd
    obtain ⟨t,five,st,qt⟩ := resumed sd qd
    exact ⟨t,.later one qa two three four five,st,qt⟩

theorem Pair.unique (a : Pair s x y second first t) (b : Pair s x y second first u) :
    t = u := by
  cases a with
  | ready x1 _ x2 x3 _ x4 x5 =>
    cases b with
    | ready y1 _ y2 y3 _ y4 y5 =>
      cases Option.some.inj (x1.symm.trans y1)
      cases Option.some.inj (x2.symm.trans y2)
      cases Option.some.inj (x3.symm.trans y3)
      cases Option.some.inj (x4.symm.trans y4)
      exact Option.some.inj (x5.symm.trans y5)
  | later x1 _ x2 x3 x4 x5 =>
    cases b with
    | later y1 _ y2 y3 y4 y5 =>
      cases Option.some.inj (x1.symm.trans y1)
      cases Option.some.inj (x2.symm.trans y2)
      cases Option.some.inj (x3.symm.trans y3)
      cases Option.some.inj (x4.symm.trans y4)
      exact Option.some.inj (x5.symm.trans y5)

end JsProof.Test262.AsyncAtomicAgent
