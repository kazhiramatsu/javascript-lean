import Test262PromiseFlowCache

/-!
The element-only drain reuses native subscription, settlement and FIFO delivery. No test listener is added to an ignored aggregate. The live ledger determines unhandled rejections after all queued element actions. The script-level getter and callback counts are fixed before any reaction runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open AsyncPromiseIter (Ledger Phase)
open AsyncPromiseDispatch (Argument Cursor Context Call Loop drain drain_iff thenSome)
open Async (bind_some)

def runner (op : Comb) : AsyncPromiseDispatch.File :=
  ⟨op,.getter [],.direct,.fulfilled,[]⟩

def phases (n : Nat) := (List.range n).map Phase.item

def beginDrain (s : Ledger) : Loop := {batch := {ledger := s}}

def reportFor (args : List Argument) (s : Ledger) (b : Loop) : Report :=
  {trace := startTrace true ++ visits false 0 args, native := true, world := b.batch.ledger, jobs := s.queue, seen := b.seen}

def getterRun (op : Comb) (xs : List Seed) : Option Report := do
  let (s,args) ← allocateAll reserve xs
  let (ctx,c) ← register op true s args
  let ready ← (Call.mk ctx (.ok c)).settle
  let last ← drain (runner op) c.counts (beginDrain ready) (phases c.index)
  return reportFor args ready last

structure Queued (op : Comb) (xs : List Seed) (r : Report) : Prop where
  stages : ∃ s args ctx c ready b,
    allocateAll reserve xs = some (s,args) ∧ Sent op true s args ctx c ∧
    (Call.mk ctx (.ok c)).settle = some ready ∧
    AsyncPromiseDispatch.Runs (runner op) c.counts (beginDrain ready) (phases c.index) b ∧
    r = reportFor args ready b

theorem getter_iff {op : Comb} {xs : List Seed} {r : Report} :
    getterRun op xs = some r ↔ Queued op xs r := by
  constructor
  · intro h
    unfold getterRun at h
    obtain ⟨⟨s,args⟩,made,h⟩ := bind_some h
    obtain ⟨⟨ctx,c⟩,hit,h⟩ := bind_some h
    obtain ⟨ready,done,h⟩ := bind_some h
    obtain ⟨b,run,h⟩ := bind_some h
    cases h
    exact ⟨s,args,ctx,c,ready,b,made,register_iff.mp hit,done,(drain_iff _ _ _ _ _).mp run,rfl⟩
  · intro h
    obtain ⟨s,args,ctx,c,ready,b,made,hit,done,run,eq⟩ := h.stages
    subst r
    unfold getterRun
    apply thenSome made
    apply thenSome (register_iff.mpr hit)
    apply thenSome done
    apply thenSome ((drain_iff _ _ _ _ _).mpr run)
    rfl

theorem Queued.counts {op : Comb} {xs : List Seed} {r : Report} (h : Queued op xs r) :
    writes .gets r.trace = 1 ∧ writes .calls r.trace = xs.length ∧
    ∃ c : Cursor, c.index = xs.length ∧ c.counts.gets = writes .gets r.trace ∧
      c.counts.base = writes .calls r.trace ∧
      ∃ s args ctx, allocateAll reserve xs = some (s,args) ∧ Sent op true s args ctx c := by
  obtain ⟨s,args,ctx,c,ready,b,made,hit,_,_,eq⟩ := h.stages
  have bound := allocate_length made
  have real := hit.counts
  have view := visit_counts true false args
  subst r
  refine ⟨view.1,view.2.trans bound,c,real.1.trans bound,real.2.1.trans view.1.symm,
    real.2.2.1.trans view.2.symm,s,args,ctx,made,hit⟩

theorem Queued.no_listener {op : Comb} {xs : List Seed} {r : Report} (h : Queued op xs r) :
    r.native = true ∧ ∃ c : Cursor, ∃ ready b,
      AsyncPromiseDispatch.Runs (runner op) c.counts (beginDrain ready) (phases xs.length) b ∧
      r.world = b.batch.ledger ∧ r.jobs = ready.queue ∧ r.seen = b.seen := by
  obtain ⟨s,args,ctx,c,ready,b,made,hit,_,run,eq⟩ := h.stages
  have bound := hit.counts.1.trans (allocate_length made)
  rw [bound] at run
  subst r
  exact ⟨rfl,c,ready,b,run,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseFlow
