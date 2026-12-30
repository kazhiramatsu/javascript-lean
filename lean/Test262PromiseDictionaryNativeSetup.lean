import Test262PromiseDictionaryNativePreserve

/-!
Start with the input promises and schedule. A native operand has already passed PromiseResolve's constructor check in the caller. A primitive is resolved to a fresh fulfilled promise. Each selected key installs its own reaction and therefore also allocates a distinct derived promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

inductive Operand where
  | native (slot : Nat)
  | primitive (x : Datum)
  deriving Repr

structure Item where
  name : Key
  operand : Operand
  deriving Repr

abbrev Settlement := Nat × Async.Outcome

structure Input where
  heap : Store
  jobs : Queue := {}
  items : List Item := []
  settle : List Settlement := []

def cast (q : Queue) : Operand → Option (Nat × Queue)
  | .native id => do
    guard (q.lookup id).isSome
    return (id,q)
  | .primitive d => do
    let t ← q.alloc.settle q.fresh (.fulfilled (.scalar d))
    return (q.fresh,t)

def initialState (x : Input) : Machine :=
  {result:=x.jobs.fresh,jobs:=x.jobs.alloc,log:=history x.heap}

def install (op : Variant) (s : Machine) (x : Item) : Option Machine := do
  let reservation := PromiseDictionaryLedger.reserve s.log.active x.name
  let (source,q) ← cast s.jobs x.operand
  let t ← applyEvent op {s with jobs:=q} (.add x.name)
  let subscribed ← attach t.jobs source (.element reservation.index)
  return {t with jobs:=subscribed}

def enumerate (op : Variant) (s : Machine) : List Item → Option Machine
  | [] => applyEvent op s .close
  | x::xs => do enumerate op (← install op s x) xs

def settleAll (q : Queue) : List Settlement → Option Queue
  | [] => some q
  | (i,r)::changes => do settleAll (← q.settle i r) changes

def start (op : Variant) (x : Input) (observe : Bool) : Option Machine := do
  let s ← enumerate op (initialState x) x.items
  let q ← settleAll s.jobs x.settle
  if observe then listener {s with jobs:=q} else return {s with jobs:=q}

def Clean (op : Variant) (s : Machine) : Prop :=
  Consistent op s.log ∧ s.checks = []

variable {op : Variant} {s t : Machine}

theorem clean_event {e : PromiseDictionaryLedger.Event}
    (ok : Clean op s) (h : applyEvent op s e = some t) : Clean op t :=
  let valid := apply_consistent ok.1 h
  ⟨valid.1,valid.2.trans ok.2⟩

theorem clean_install {x : Item} (ok : Clean op s) (h : install op s x = some t) : Clean op t := by
  unfold install at h
  obtain ⟨⟨source,q⟩,_,h⟩ := Async.bind_some h
  obtain ⟨u,action,h⟩ := Async.bind_some h
  obtain ⟨v,_,h⟩ := Async.bind_some h
  cases h
  exact clean_event (s:={s with jobs:=q}) (t:=u) ok action

theorem clean_enumerate {xs : List Item} (ok : Clean op s) (h : enumerate op s xs = some t) :
    Clean op t := by
  induction xs generalizing s with
  | nil => exact clean_event ok h
  | cons x xs ih =>
    rw [enumerate] at h
    obtain ⟨u,action,h⟩ := Async.bind_some h
    exact ih (clean_install ok action) h

theorem clean_listen (ok : Clean op s) (h : listener s = some t) : Clean op t := by
  unfold listener at h
  obtain ⟨q,_,h⟩ := Async.bind_some h
  obtain ⟨u,_,h⟩ := Async.bind_some h
  cases h
  exact ok

theorem launched {x : Input} {observe : Bool} {watch : Observer}
    (h : start op x observe = some t) : Correct op watch t := by
  unfold start at h
  obtain ⟨u,p,h⟩ := Async.bind_some h
  obtain ⟨q,_,h⟩ := Async.bind_some h
  have ready := clean_enumerate ⟨initial op x.heap,rfl⟩ p
  have clean : Clean op t := by
    cases observe with
    | false => cases h; exact ready
    | true => exact clean_listen (s:={u with jobs:=q}) ready h
  refine ⟨clean.1,?_⟩
  rw [clean.2]; intro _ no; cases no
end JsProof.Test262.PromiseDictionaryNative
