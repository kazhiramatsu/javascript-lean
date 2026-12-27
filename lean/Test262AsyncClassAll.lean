import Test262AsyncClassAllOrder

/-!
Relate initialization to the actual order of the synchronous observations,
the restored outer method if present, and evaluation of every argument
before any of its await jobs can run.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes
open Classes.PrivateGenerator (Table World)
open AsyncElements (bindSome guardSome)

def during (gen : Bool) (r : AsyncElements.Return) : AsyncElements.Queue Batch :=
  let h : Batch := {heap := r.now}
  let first := (AsyncElements.launch gen r.value h {heap := r.whenReady}).getD
    ⟨{},h,h,none,false⟩
  let ready := if gen then (AsyncElements.advance (fun _ _ => none) first .awaitReturn).getD first
    else first
  {ready with ledger := {ready.ledger with queue := []}}

private def link (q : AsyncElements.Queue Batch) (answer : Option Batch) : Option Machine := do
  let started ← answer >>= AsyncElements.beginAdoption q
  attach started.heap started

theorem Program.reacted {p : Program} {table : Table} {gen : Bool} {expected : Datum}
    {r : AsyncElements.Return} {m : Machine}
    (ok : p.react table gen expected r = some m) :
    r.value = expected ∧
    ∃ b q, begin p.kind table p.requests (if gen then r.whenReady else r.now) = some b ∧
      AsyncElements.beginAdoption (during gen r) b = some q ∧ q.heap = b ∧
      attach b q = some m := by
  have split : p.react table gen expected r =
      link (during gen r) (p.assertions table expected r.value
        {heap := if gen then r.whenReady else r.now}) := by
    cases gen <;> rfl
  rw [split] at ok
  unfold link at ok
  obtain ⟨q,start,attach⟩ := bindSome ok
  obtain ⟨answer,returned,adopt⟩ := bindSome start
  unfold assertions at returned
  obtain ⟨same,submitted⟩ := guardSome returned
  have heap : q.heap = answer := by
    unfold AsyncElements.beginAdoption at adopt
    obtain ⟨_,_,back⟩ := bindSome adopt
    cases back
    rfl
  rw [heap] at attach
  exact ⟨(Harness.same_iff _ _).mp same,answer,q,submitted,adopt,heap,attach⟩

def Program.Started (p : Program) (w : World) (m : Machine) : Prop :=
  match p.observer with
  | .direct checks =>
    ∃ events h, Fields.Completes [] w.heap checks events h ∧
      begin p.kind w.table p.requests h = some m.active ∧ m.outside = none
  | .nested e expected =>
    ∃ seen restored r b q,
      WithProperties.Completes (applyCode 12) w.heap e.setup.tail seen ∧
      e.Recovered seen restored ∧ e.Entered (applyCode 12) restored r ∧ r.value = expected ∧
      begin p.kind w.table p.requests r.whenReady = some b ∧
      AsyncElements.beginAdoption (during e.generator r) b = some q ∧ q.heap = b ∧
      attach b q = some m

theorem Program.started {p : Program} {w : World} {m : Machine} (ok : p.initialize w = some m) :
    p.Started w m := by
  unfold Program.initialize at ok
  unfold Started
  cases side : p.observer <;> rw [side] at ok
  case direct checks =>
    obtain ⟨⟨events,h⟩,first,ok⟩ := bindSome ok
    obtain ⟨child,done,ok⟩ := bindSome ok
    cases ok
    exact ⟨events,h,Fields.completed first,done,rfl⟩
  case nested e expected =>
    obtain ⟨seen,first,ok⟩ := bindSome ok
    obtain ⟨restored,probe,ok⟩ := bindSome ok
    obtain ⟨r,call,ok⟩ := bindSome ok
    obtain ⟨value,b,q,issued,adopt,heap,attached⟩ := reacted ok
    have enter := (AsyncElements.Entry.enter_iff _ _ _ _).mp call
    have same : (if e.generator then r.whenReady else r.now) = r.whenReady := by
      cases gen : e.generator
      · rw [AsyncElements.Entry.Entered,gen,ite_eq_right Bool.false_ne_true] at enter
        exact enter.2.symm
      · rfl
    rw [same] at issued
    exact ⟨seen,restored,r,b,q,WithProperties.execute_sound first,
      AsyncElements.Entry.recovered probe,enter,value,issued,adopt,heap,attached⟩

end JsProof.Test262.AsyncClassAll

/-!
All positive Scripts in this profile require the async host and the
pinned property helper. A notification alone is insufficient. The checked
execution ends only after the complete shared FIFO has been drained.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open AsyncElements (bindSome)

def Program.Execution (p : Program) (last : Machine) : Prop :=
  ∃ w first, instantiate p.kind p.subject = some w ∧ p.initialize w = some first ∧
    Runs p.expected first p.order last

def Program.Success (p : Program) (last : Machine) : Prop :=
  p.Execution last ∧ last.complete = true

theorem Program.run_iff (p : Program) (last : Machine) :
    p.run = some last ↔ p.Execution last := by
  unfold run start
  constructor
  · intro ok
    obtain ⟨first,start,ran⟩ := bindSome ok
    obtain ⟨w,made,init⟩ := bindSome start
    exact ⟨w,first,made,init,(drain_iff _ _ _ _).mp ran⟩
  · rintro ⟨w,first,made,init,steps⟩
    simp only [made,Option.bind_eq_bind,Option.bind_some,init]
    exact (drain_iff _ _ _ _).mpr steps

theorem Program.Execution.unique {p : Program} {last other}
    (a : p.Execution last) (b : p.Execution other) : last = other :=
  Option.some.inj (((run_iff _ _).mpr a).symm.trans ((run_iff _ _).mpr b))

theorem Program.check_iff (p : Program) : p.check = true ↔ ∃ last, p.Success last := by
  unfold check
  constructor
  · intro ok
    cases run : p.run with
    | none => rw [run] at ok; cases ok
    | some last =>
      rw [run] at ok
      exact ⟨last,(run_iff _ _).mp run,ok⟩
  · rintro ⟨last,execution,done⟩
    rw [(run_iff _ _).mpr execution]
    exact done

theorem Program.Success.post {p : Program} {last} (ok : p.Success last) :
    ∃ w first, Ready p.kind p.subject w ∧ p.Started w first ∧
      Runs p.expected first p.order last ∧ last.active.slots = p.expected.map some ∧
      last.active.reported = some true ∧ last.active.ledger.queue = [] ∧
      last.active.ledger.unhandled = [] := by
  obtain ⟨⟨w,first,made,init,ran⟩,complete⟩ := ok
  exact ⟨w,first,ready made,started init,ran,ran.ordered complete⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p last, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success last

theorem pass {src header body : String} {ts : Input} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p) (ok : p.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := p.check_iff.mp ok
  exact ⟨ts,p,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.check = true := by
  obtain ⟨ts,p,last,lex,parsed,done⟩ := ok
  exact ⟨ts,p,lex,parsed,p.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p last w first,
      LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success last ∧
      Ready p.kind p.subject w ∧ p.Started w first ∧ Runs p.expected first p.order last ∧
      last.active.slots = p.expected.map some ∧ last.active.reported = some true ∧
      last.active.ledger.queue = [] ∧ last.active.ledger.unhandled = [] := by
  obtain ⟨ts,p,last,lex,parsed,done⟩ := ok
  obtain ⟨w,first,result⟩ := done.post
  exact ⟨ts,p,last,w,first,lex,parsed,done,result⟩

/-! If the resolve-element callback is repeated after its own derived
promise has settled, even the ledger is unchanged. On the final fresh
element the aggregate installs exactly one comparison, at the FIFO tail. -/

theorem Batch.duplicate {b : Batch} {i k : Nat} {old : Values.Datum} {r : Async.Outcome}
    (done : cell i b.slots = some (some old))
    (retired : b.ledger.lookup k = some (.settled r)) (new : Values.Datum) :
    b.commit i k new = some b := by
  unfold commit
  rw [already_called done new]
  change (b.ledger.settle k undef >>= _) = _
  rw [Async.State.settle_ignored retired]
  rfl

theorem Batch.last_fresh {b : Batch} {i k : Nat}
    (openSlot : cell i b.slots = some none) (last : vacant b.slots = 1)
    (pending : b.ledger.lookup 0 = some (.pending [.compare]))
    (unused : b.ledger.lookup k = some (.pending [])) (distinct : k ≠ 0)
    (x : Values.Datum) :
    ∃ after, b.commit i k x = some after ∧ vacant after.slots = 0 ∧
      cell i after.slots = some (some x) ∧
      after.ledger.lookup 0 = some (.settled (.fulfilled (.object 3))) ∧
      after.ledger.queue = b.ledger.queue ++ [(.compare,.fulfilled (.object 3))] := by
  obtain ⟨slots,wrote,hit,count,_⟩ := fill_open openSlot x
  rw [last] at count
  have empty : vacant slots = 0 := Nat.succ.inj count.symm
  let value := Async.Outcome.fulfilled (.object 3)
  let posted := b.ledger.notify 0 [.compare] value
  have advanced : aggregate b.ledger true slots = some posted := by
    unfold aggregate
    rw [empty]
    exact Async.State.settle_pending pending value rfl
  have free : posted.lookup k = some (.pending []) :=
    (b.ledger.notify_preserves 0 k [.compare] value distinct.symm).trans unused
  let final := posted.notify k [] undef
  have cleared : posted.settle k undef = some final :=
    Async.State.settle_pending free undef rfl
  refine ⟨{b with slots,ledger := final},?_,empty,hit,?_,?_⟩
  · unfold commit
    rw [wrote]
    change (aggregate b.ledger true slots >>= _) = _
    rw [advanced]
    change (posted.settle k undef >>= _) = _
    rw [cleared]
    rfl
  · exact (posted.notify_preserves k 0 [] undef distinct).trans (b.ledger.put_here _ _)
  · exact List.append_nil (b.ledger.queue ++ [(.compare,value)])

end JsProof.Test262.AsyncClassAll
