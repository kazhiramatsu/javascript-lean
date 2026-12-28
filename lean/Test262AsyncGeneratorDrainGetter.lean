import Test262AsyncGeneratorDrainObservers
import Test262AsyncGeneratorGetter

/-!
Source bridge for a native promise with a throwing constructor.
The completed and suspended-start programs reject the fresh method
promise during the calling turn. At suspended yield the body may
instead catch the exception and return a replacement value.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record)
open AsyncGeneratorGetter (Client Plan Evidence installed invoked exception
  firstExpected firstOutput nextResult deliver on pair assertions ready
  yielded returnRequest catching catchReturn returned)
open Values (Text)

def rejectGetter (id : Nat) (e : Async.Value) : List AsyncGeneratorGetter.Op :=
  [.alloc,.call (pair id) (.rejected e),.alloc,on id (id+1),.alloc,deliver (id+1) (id+2)]

def closing (id broken : Nat) (msg : Text) (initial : Client) (plan : Plan) : Prop :=
  ∃ e h, AsyncGeneratorGetter.abrupt msg initial.heap = some (e,h) ∧
    h = invoked msg ∧ h.node e = some (exception msg) ∧
    run {} [.call (.leave id (.promise broken)),.abrupt id (.object e)] =
      some ({},[(id,.reject (.object e))]) ∧
    plan = ({initial with heap := h,result := none},rejectGetter id (.object e))

theorem closes (id broken : Nat) (msg : Text) (c : Client) (ok : c.heap = installed) :
    ∃ plan, AsyncGeneratorGetter.close c msg id = some plan ∧ closing id broken msg c plan := by
  have step := AsyncGeneratorGetter.raised msg
  rw [AsyncGeneratorGetter.close,ok,step]
  refine ⟨_,rfl,5,invoked msg,?_,rfl,rfl,?_,rfl⟩
  · rw [ok,step]
  · change (do
      let (t,rs) ← run ⟨.waiting id (.promise broken) [] [],none⟩ [.abrupt id (.object 5)]
      pure (t,[] ++ rs)) = _
    rw [run,abrupt]
    rfl

def Protocol (p : AsyncGeneratorGetter.Program) : Prop :=
  match p.position with
  | .unopened =>
    let c : Client := {heap := installed}
    ∃ plan, p.begin c = some plan ∧ closing 1 p.position.broken p.source.message c plan
  | .completed x =>
    let c := (ready p.source x p.message).client
    let checks := firstOutput.tests x
    ∃ plan : Plan, c.marked = true ∧
      AsyncGeneratorGetter.dispatch p c 3 (nextResult 2) =
        some (plan.1,assertions checks ++ plan.2 ++ [AsyncGeneratorGetter.fulfil 3 Async.undef]) ∧
      closing 4 p.position.broken p.source.message (c.record checks) plan
  | .yielding _ v _ =>
    AsyncGeneratorGetter.handle p (AsyncGeneratorGetter.pop (yielded p)) returnRequest =
      some (catching p v) ∧
    AsyncGeneratorGetter.handle p (AsyncGeneratorGetter.pop (catching p v)) (catchReturn v) =
      some (returned p v)

theorem protocol {p : AsyncGeneratorGetter.Program} {js s} (h : Evidence p js s) : Protocol p := by
  obtain ⟨src,pos,msg⟩ := p
  cases pos with
  | unopened => exact closes 1 0 src.message {heap := installed} rfl
  | completed x =>
    have eq : x = firstExpected := h.expected
    subst x
    obtain ⟨plan,step,done⟩ := closes 4 1 src.message
      ((ready src firstExpected msg).client.record (firstOutput.tests firstExpected)) rfl
    refine ⟨plan,rfl,?_,done⟩
    change (do
      let (c,ops) ← AsyncGeneratorGetter.close
        ((ready src firstExpected msg).client.record (firstOutput.tests firstExpected)) src.message 4
      pure (c,assertions (firstOutput.tests firstExpected) ++ ops ++ [AsyncGeneratorGetter.fulfil 3 Async.undef])) = _
    rw [step]
    rfl
  | yielding x v last =>
    exact ⟨AsyncGeneratorGetter.abrupt_lookup src x v last msg,
      AsyncGeneratorGetter.local_return src x v last msg⟩

def Checked (strict : Bool) (source : String) :=
  ∃ ts p js s, LexedWith AsyncGeneratorGetter.lexAll strict source ts ∧
    AsyncGeneratorGetter.parse ts = some p ∧ Evidence p js s ∧ Protocol p

theorem checked_iff {strict source} : Checked strict source ↔ AsyncGeneratorGetter.Pass strict source := by
  constructor
  · rintro ⟨ts,p,js,s,lex,read,ev,_⟩
    exact ⟨ts,p,lex,read,js,s,ev.execution,ev.result.status⟩
  · intro h
    obtain ⟨ts,p,js,s,lex,read,ev⟩ := h.evidence
    exact ⟨ts,p,js,s,lex,read,ev,protocol ev⟩

end JsProof.Test262.AsyncGeneratorDrain
