import Test262PromiseFlowStop

/-!
Register native subscriptions using the shared combinator dispatch semantics. The empty setup argument describes the installed method itself. The actual inputs are the separately allocated promise references. Both the computed cursor and the source-visible trace determine one read of the getter and one resolve call per iterated value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open AsyncPromiseIter (Ledger)
open AsyncPromiseDispatch (Argument Cursor Context Cached Registered Setup walk walk_iff resolve cache)
open Async (bind_some)

def reserve : Ledger := ({} : Ledger).alloc

def allocate (w : Ledger) : Seed → Option (Ledger × Nat)
  | .pending => some (w.alloc,w.fresh)
  | .ready reject n =>
    let v := AsyncPromiseDispatch.numberValue n
    AsyncPromiseDispatch.fresh w (if reject then .rejected v else .fulfilled v)

def allocateAll : Ledger → List Seed → Option (Ledger × List Argument)
  | w,[] => some (w,[])
  | w,x :: xs => do
    let (t,i) ← allocate w x
    let (out,args) ← allocateAll t xs
    return (out,.promise i :: args)

theorem allocate_length {s t : Ledger} {xs : List Seed} {args : List Argument}
    (ok : allocateAll s xs = some (t,args)) : args.length = xs.length := by
  induction xs generalizing s args with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [allocateAll] at ok
    obtain ⟨⟨w,i⟩,_,more⟩ := bind_some ok
    obtain ⟨⟨u,rest⟩,p,eq⟩ := bind_some more
    cases eq
    exact congrArg Nat.succ (ih p)

def hook (getter : Bool) : Setup :=
  if getter then .getter [] else .numbered false []

def context (op : Comb) (getter : Bool) (args : List Argument) (c : Cached) : Context :=
  ⟨op,hook getter,args,c⟩

def register (op : Comb) (getter : Bool) (w : Ledger) (args : List Argument) :
    Option (Context × Cursor) := do
  let selected ← cache (hook getter) .direct
  let env := context op getter args selected
  let .ok last ← walk env (env.begin w) args | none
  return (env,last)

structure Sent (op : Comb) (getter : Bool) (w : Ledger) (args : List Argument)
    (ctx : Context) (last : Cursor) : Prop where
  selected : cache (hook getter) .direct = some ctx.selected
  same : ctx = context op getter args ctx.selected
  registered : Registered ctx (ctx.begin w) args last

theorem register_iff {op : Comb} {getter : Bool} {w : Ledger} {args : List Argument}
    {ctx : Context} {last : Cursor} :
    register op getter w args = some (ctx,last) ↔ Sent op getter w args ctx last := by
  constructor
  · intro h
    unfold register at h
    obtain ⟨selected,hit,more⟩ := bind_some h
    obtain ⟨r,walked,eq⟩ := bind_some more
    cases r with
    | error => cases eq
    | ok post =>
      cases eq
      exact ⟨hit,rfl,(walk_iff _ _ _ _).mp walked⟩
  · intro h
    unfold register
    have endStep := (walk_iff _ _ _ _).mpr h.registered
    rw [h.selected]
    change (do
      let env := context op getter args ctx.selected
      let .ok c ← walk env (env.begin w) args | none
      pure (env,c)) = some (ctx,last)
    rw [← h.same]
    dsimp only
    rw [endStep]
    rfl

theorem Sent.counts {op : Comb} {getter : Bool} {w : Ledger} {args : List Argument}
    {ctx : Context} {last : Cursor} (h : Sent op getter w args ctx last) :
    last.index = args.length ∧ last.counts.gets = getter.toNat ∧
      last.counts.base = args.length ∧ last.counts.subclass = 0 := by
  obtain ⟨idx,c⟩ := h.registered.effects
  change last.index = 0 + _ at idx
  rw [Nat.zero_add] at idx
  refine ⟨idx,?_⟩
  rw [c,h.same]
  have hit := h.selected
  generalize ctx.selected = sel at hit ⊢
  cases getter <;> cases hit <;>
    simp only [Context.begin,context,AsyncPromiseDispatch.Counts.add,
      AsyncPromiseDispatch.increase,AsyncPromiseDispatch.Cached.initial,Nat.zero_add] <;> exact ⟨rfl,rfl,rfl⟩

theorem Sent.reuses {op : Comb} {getter : Bool} {w : Ledger} {args : List Argument}
    {ctx : Context} {last : Cursor} (h : Sent op getter w args ctx last)
    (s : Ledger) (id : Nat) :
    resolve s (ctx.selected.delegate (.promise id)) = some (s,id) :=
  AsyncPromiseDispatch.reuse h.selected s id

def startTrace (getter : Bool) : Trace :=
  [.construct,.getResolve] ++ effective getter .gets ++ [.acquire]

def visits (thenProbe : Bool) : Nat → List Argument → Trace
  | _,[] => [.step,.done,.returned]
  | i,_ :: args =>
    [.step,.done,.value,.resolve i] ++ effective (!thenProbe) .calls ++
      [.getThen i,.thenCall i] ++ effective thenProbe .calls ++ visits thenProbe (i+1) args

theorem visits_writes (b : Bool) (start : Nat) (args : List Argument) :
    writes .calls (visits b start args) = args.length ∧ writes .gets (visits b start args) = 0 := by
  induction args generalizing start with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases b <;> exact ⟨congrArg Nat.succ (ih (start+1)).1,(ih (start+1)).2⟩

theorem visit_counts (getter thenProbe : Bool) (args : List Argument) :
    let trace := startTrace getter ++ visits thenProbe 0 args
    writes .gets trace = getter.toNat ∧ writes .calls trace = args.length := by
  have hits := visits_writes thenProbe 0 args
  dsimp only
  rw [writes_append,writes_append,hits.1,hits.2]
  cases getter <;> exact ⟨rfl,Nat.zero_add _⟩

end JsProof.Test262.PromiseFlow
