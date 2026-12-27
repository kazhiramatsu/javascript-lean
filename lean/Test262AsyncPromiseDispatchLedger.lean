import Test262AsyncPromiseDispatchWalk

/-!
Input evaluation, static resolve lookup, synchronous registration and
asynchronous job execution are distinct. Only an actual failed source
assertion creates an abrupt call. Unsupported states continue to be none.
Reserve identities for the aggregate and its explicit derived promises.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Batch Work Phase Verdict bindSome reserved listen arrayResult
  assertionFailure undef)

def aggregate : Async.Outcome := .rejected (.object 1)

def Route.reserve : Route → Ledger
  | .inlineReport => ({} : Ledger).alloc.alloc
  | _ => reserved

def Route.subscribe (route : Route) (s : Ledger) : Option Ledger :=
  match route with
  | .inlineReport => s.subscribe 0 .inspect
  | _ => listen s

def Route.tail : Route → List Phase
  | .inlineReport => [.inspect]
  | _ => [.inspect,.report]

def Context.begin (ctx : Context) (s : Ledger) : Cursor :=
  ⟨s,ctx.selected.initial,0⟩

structure Call where
  context : Context
  result : Except Cursor Cursor
  deriving Repr

def Call.cursor (call : Call) : Cursor :=
  match call.result with | .ok c | .error c => c

def Call.aborted (call : Call) : Bool :=
  match call.result with | .ok _ => false | .error _ => true

def File.begin (f : File) : Option Call := do
  let (s,args) ← materialize f.route.reserve f.setup.values
  let selected ← cache f.setup f.target
  let ctx := Context.mk f.operation f.setup args selected
  return ⟨ctx,← walk ctx (ctx.begin s) args⟩

def File.Registers (f : File) (ctx : Context) (final : Cursor) : Prop :=
  ∃ s, materialize f.route.reserve f.setup.values = some (s,ctx.input) ∧
    cache f.setup f.target = some ctx.selected ∧ ctx.operation = f.operation ∧
    ctx.setup = f.setup ∧ Registered ctx (ctx.begin s) ctx.input final

theorem thenSome {α β : Type} {m : Option α} {f : α → Option β} {a : α} {b : β}
    (first : m = some a) (rest : f a = some b) : (m >>= f) = some b := by
  rw [first]
  exact rest

theorem File.begin_iff (f : File) (ctx : Context) (final : Cursor) :
    f.begin = some ⟨ctx,.ok final⟩ ↔ f.Registers ctx final := by
  unfold begin Registers
  constructor
  · intro result
    obtain ⟨⟨s,args⟩,made,result⟩ := bindSome result
    obtain ⟨sel,got,result⟩ := bindSome result
    obtain ⟨_,ran,done⟩ := bindSome result
    cases done
    exact ⟨s,made,got,rfl,rfl,(walk_iff _ _ _ _).mp ran⟩
  · rintro ⟨s,made,got,op,setup,ran⟩
    obtain ⟨op',setup',args,sel⟩ := ctx
    change op' = _ at op
    change setup' = _ at setup
    subst op' setup'
    refine thenSome made ?_
    refine thenSome got ?_
    exact thenSome ((walk_iff _ _ _ _).mpr ran) rfl

theorem File.Registers.counts {f : File} {ctx : Context} {final : Cursor}
    (ok : f.Registers ctx final) :
    final.index = f.setup.values.length ∧
    final.counts = ctx.selected.initial.add ctx f.setup.values.length ∧
    final.counts.gets = ctx.selected.descriptor.getter.toNat := by
  obtain ⟨s,made,_,_,_,ran⟩ := ok
  have lengthEq := materialize_length made
  obtain ⟨a,b⟩ := ran.effects
  rw [lengthEq] at a b
  change final.index = 0 + _ at a
  rw [Nat.zero_add] at a
  refine ⟨a,b,ran.gets.trans ?_⟩
  exact Nat.zero_add _

def Call.settle (call : Call) : Option Ledger :=
  match call.result with
  | .error c => c.ledger.settle 0 assertionFailure
  | .ok c =>
    if c.index == 0 then
      match call.context.operation with
      | .any => c.ledger.settle 0 aggregate
      | .all | .allSettled => c.ledger.settle 0 arrayResult
      | .race => some c.ledger
    else some c.ledger

structure Loop where
  batch : Batch
  seen : List Async.Outcome := []
  deriving Repr

def Call.start (call : Call) (route : Route) : Option Loop := do
  let ready ← call.settle
  return {batch := {ledger := ← route.subscribe ready}}

def Call.pending (call : Call) : Bool :=
  !call.aborted && call.cursor.index == 0 && call.context.operation == .race

def Call.plan (call : Call) (route : Route) : List Phase :=
  if call.pending then [] else
    (List.range call.cursor.index).map Phase.item ++ route.tail

theorem Call.start_post {call : Call} {route : Route} {first : Loop}
    (ran : call.start route = some first) :
    ∃ s, call.settle = some s ∧ route.subscribe s = some first.batch.ledger ∧
      first.seen = [] ∧ first.batch.inspected = none ∧ first.batch.verdict = none ∧
      first.batch.notices = [] := by
  unfold start at ran
  obtain ⟨s,made,ran⟩ := bindSome ran
  obtain ⟨_,listening,ran⟩ := bindSome ran
  cases ran
  exact ⟨s,made,listening,rfl,rfl,rfl,rfl⟩

theorem empty_any (setup : Setup) (selected : Cached) :
    let ctx := Context.mk .any setup [] selected
    Call.settle ⟨ctx,.ok (ctx.begin reserved)⟩ =
      some (reserved.notify 0 [] aggregate) := rfl

theorem empty_race (setup : Setup) (selected : Cached) :
    let ctx := Context.mk .race setup [] selected
    let call := Call.mk ctx (.ok (ctx.begin reserved))
    call.settle = some reserved ∧ call.pending = true ∧
      call.plan .fulfilled = [] := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseDispatch
