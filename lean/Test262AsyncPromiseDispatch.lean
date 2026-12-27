import Test262AsyncPromiseDispatchRead
import Test262AsyncPromiseDispatchResult

/-!
A certificate witnesses setup and the original input allocation, one
lookup and the actual ordered wrapper calls. The final observer runs only
after the element reactions. Every accepted program executes at least one
source assertion, with a separate proof for probes in a synchronous body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Batch Phase)

def File.Tested (f : File) (ctx : Context) : Prop :=
  f.checks ≠ [] ∨ ∃ x xs rest, ctx.input = x::xs ∧
    checksResolve ctx.selected [x] = true::rest

theorem File.Registers.tested {f : File} {ctx : Context} {final : Cursor}
    (registered : f.Registers ctx final)
    (observed : f.observed ⟨ctx,.ok final⟩ = true) : f.Tested ctx := by
  cases checks : f.checks with
  | cons a as => exact .inl (by rw [checks]; intro h; cases h)
  | nil =>
    right
    obtain ⟨_,_,_,_,_,ran⟩ := registered
    unfold File.observed at observed
    rw [checks] at observed
    cases input : ctx.input with
    | nil => simp only [input] at observed; cases observed
    | cons x xs =>
      rw [input] at ran
      cases ran with
      | next sent _ =>
        cases actual : checksResolve ctx.selected [x] with
        | nil =>
          simp only [input,actual] at observed
          change ((final.index != 0) && false) = true at observed
          rw [Bool.and_false] at observed
          cases observed
        | cons b bs =>
          have every := sent.1
          rw [actual] at every
          have yes := every _ (.head _)
          exact ⟨x,xs,bs,rfl,by rw [actual,yes]⟩

def File.Post (f : File) (ctx : Context) (final : Cursor) (last : Loop) : Prop :=
  f.Registers ctx final ∧ f.Tested ctx ∧
  final.index = f.setup.values.length ∧
  final.counts = ctx.selected.initial.add ctx f.setup.values.length ∧
  final.counts.gets = ctx.selected.descriptor.getter.toNat ∧
  ∃ first middle r errors,
    Call.start ⟨ctx,.ok final⟩ f.route = some first ∧ first.seen = [] ∧
    first.batch.inspected = none ∧ first.batch.notices = [] ∧
    Runs f final.counts first ((List.range final.index).map Phase.item) middle ∧
    middle.batch.notices = [] ∧ middle.batch.inspected = none ∧
    middle.seen = f.setup.outcomes ∧
    Runs f final.counts middle f.route.tail last ∧
    last.seen = middle.seen ∧ last.batch.inspected = some r ∧
    expected f.operation f.setup.outcomes = some r ∧
    f.route.observer last.seen r = some errors ∧
    (∀ a ∈ f.checks, a.holds f.setup final.counts errors = true) ∧
    last.batch.ledger.queue = [] ∧ last.batch.ledger.unhandled = [] ∧
    last.batch.verdict = some .verified ∧ last.batch.notices = [true]

theorem File.Success.post {f : File} {out : ResultView} (done : f.Success out) :
    ∃ ctx final, out.call = ⟨ctx,.ok final⟩ ∧ f.Post ctx final out.last := by
  obtain ⟨⟨ctx,result⟩,last⟩ := out
  obtain ⟨⟨beginning,first,started,steps⟩,active,pending,observed,seen,expectedEq,complete⟩ := done
  cases result with
  | error => cases active
  | ok final =>
    let call := Call.mk ctx (.ok final)
    have registered := (f.begin_iff ctx final).mp beginning
    have tested := registered.tested observed
    obtain ⟨n,c,g⟩ := registered.counts
    obtain ⟨_,_,_,empty,idle,_,silent⟩ := Call.start_post started
    have plan : call.plan f.route =
        (List.range final.index).map Phase.item ++ f.route.tail := by
      change call.pending = false at pending
      rw [Call.plan,pending]
      rfl
    change Runs f final.counts first (call.plan f.route) last at steps
    rw [plan] at steps
    obtain ⟨mid,r,errors,items,quiet,untouched,_,listener,same,reply,arm,claims⟩ :=
      Runs.observed steps complete
    exact ⟨ctx,final,rfl,registered,tested,n,c,g,first,mid,r,errors,started,empty,idle,silent,
      items,quiet.trans silent,untouched.trans idle,same.symm.trans seen,listener,same,reply,
      expectedEq.symm.trans reply,arm,claims,Batch.complete_post complete⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f ctx final last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Success ⟨⟨ctx,.ok final⟩,last⟩ ∧ f.Post ctx final last := by
  obtain ⟨ts,f,⟨call,last⟩,lex,parsed,done⟩ := ok
  obtain ⟨ctx,final,eq,report⟩ := done.post
  change call = _ at eq
  subst call
  exact ⟨ts,f,ctx,final,last,lex,parsed,done,report⟩

end JsProof.Test262.AsyncPromiseDispatch
