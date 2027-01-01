import FlowAsyncPromiseIterAcquire

/-! The aggregate returns a promise even on acquisition failure.
    Installing the inspect listener subsequently consumes the pending
    rejection. A thrown synchronous exception takes a separate path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (Prepared bindSome)
variable {f : File} {m : System} {items : Items} {t : World}

theorem prepared (subject : Subject) : ∃ a, Prepared subject a := by
  obtain ⟨got,log,read⟩ : ∃ got log, AsyncPromiseIter.acquire subject = (got,log) :=
    ⟨_,_,rfl⟩
  have a := (AsyncPromiseIter.acquire_iff _ _ _).mp read
  cases got with
  | error => exact ⟨_,.failed a⟩
  | ok it =>
    cases it with
    | native => exact ⟨_,.stringOrEmpty a⟩
    | custom it =>
      have bad := (AsyncPromiseIter.custom_abrupt it).1
      have done := (AsyncPromiseIter.step_no_close (input := it.next.advance) bad it.hasReturn).1
      exact ⟨_,.stopped a bad done⟩

theorem invoke_iff :
    Runs m (invoke f.op f.input) initial items t ↔
      ∃ a p, Prepared f.input a ∧ AsyncPromiseIter.invoke f.op a = some ⟨p,.ok 0⟩ ∧
        items = a.result ∧ t = ⟨a.effects,{ledger := p}⟩ := by
  constructor
  · intro run
    obtain ⟨a,got⟩ := prepared f.input
    obtain ⟨rfl,p,ready,rfl⟩ := (invoke_exact f.op got).mp run
    exact ⟨a,p,got,by rw [AsyncPromiseIter.invoke,ready]; rfl,rfl,rfl⟩
  · rintro ⟨a,p,got,call,rfl,rfl⟩
    unfold AsyncPromiseIter.invoke at call
    obtain ⟨q,post,done⟩ := bindSome call
    cases done
    exact (invoke_exact f.op got).mpr ⟨rfl,_,post,rfl⟩

def listen : Code Unit :=
  record (fun p => p.subscribe 0 .inspect) <|
    record (fun p => p.subscribe 1 .report) (.done ())

theorem listen_exact {s : World} :
    Stage m listen s () (AsyncPromiseIter.listen s.ledger) [] := by
  rw [AsyncPromiseIter.listen]
  apply Stage.record
  exact fun _ => Stage.change _

def continueCall (catches : Bool) : Except Failure Nat → Code Unit
  | .ok id => if id == 0 then listen else .blocked "wrong aggregate capability"
  | .error _ => if catches then .read fun s =>
      .write {s with batch := {s.batch with notices := [false]}} (.done ())
    else .blocked "uncaught synchronous exception"

theorem continuation_iff {log : Log} {p : Ledger} {catches : Bool} {r : Except Failure Nat} :
    Runs m (continueCall catches r) ⟨log,{ledger := p}⟩ () t ↔
      ∃ b, AsyncPromiseIter.continueCall catches ⟨p,r⟩ = some b ∧ t = ⟨log,b⟩ := by
  cases r with
  | error why =>
    cases catches
    · constructor
      · intro h; cases h
      · rintro ⟨_,h,_⟩; cases h
    · constructor
      · intro h
        cases Runs.write_iff.mp (Runs.read_iff.mp h)
        exact ⟨_,rfl,rfl⟩
      · rintro ⟨_,h,rfl⟩
        cases h
        exact .read (.write .done)
  | ok id =>
    cases id with
    | succ =>
      constructor
      · intro h; cases h
      · rintro ⟨_,h,_⟩; cases h
    | zero =>
      constructor
      · intro h
        obtain ⟨_,q,post,rfl⟩ := listen_exact.mp h
        change AsyncPromiseIter.listen p = some q at post
        exact ⟨{ledger := q},by
          change (AsyncPromiseIter.listen p >>= _) = _
          rw [post]; rfl,by simp only [World.emit,List.append_nil]; rfl⟩
      · rintro ⟨b,h,rfl⟩
        change (AsyncPromiseIter.listen p >>= _) = _ at h
        obtain ⟨q,post,h⟩ := bindSome h
        cases h
        exact listen_exact.mpr ⟨rfl,q,post,by simp only [World.emit,List.append_nil]; rfl⟩

def start (f : File) : Code Items :=
  (invoke f.op f.input).bind fun items =>
    (continueCall f.catches (.ok 0)).bind fun _ => .done items

theorem start_iff :
    Runs m (start f) initial items t ↔
      ∃ a b, AsyncPromiseIter.prepare f.input = some a ∧ f.start a = some b ∧
        items = a.result ∧ t = ⟨a.effects,b⟩ := by
  rw [start,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,call,rest⟩
    obtain ⟨a,p,got,normal,rfl,rfl⟩ := invoke_iff.mp call
    obtain ⟨_,v,installed,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨b,sub,rfl⟩ := continuation_iff.mp installed
    refine ⟨a,b,(AsyncPromiseIter.prepare_iff _ _).mpr got,?_,rfl,rfl⟩
    rw [AsyncPromiseIter.File.start,normal]
    exact sub
  · rintro ⟨a,b,read,started,rfl,rfl⟩
    obtain ⟨p,call,_⟩ := AsyncPromiseIter.File.returned started
    rw [AsyncPromiseIter.File.start,call] at started
    exact ⟨_,_,invoke_iff.mpr ⟨a,p,(AsyncPromiseIter.prepare_iff _ _).mp read,call,rfl,rfl⟩,
      Runs.bind_iff.mpr ⟨(),_,continuation_iff.mpr ⟨b,started,rfl⟩,.done⟩⟩

end JsProof.Test262.AsyncPromiseIterComposition
