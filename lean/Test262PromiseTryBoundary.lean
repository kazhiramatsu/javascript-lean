
import Test262PromiseTry
import Test262AsyncPromiseTryTape
import Test262Reflexivity

/-!
This module is an independent version diagnostic. No Script in this
directory is a positive target. The paired readings differ only in how
Promise.try handles a normal callback returning a native promise of the
same constructor. The receiver and constructor families are bound by
the source reader. No call can override the constructor or then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PromiseTry.Boundary
open AsyncPromiseTry (Family Invocation)
open PromiseMethod (World Pair Job)

def edition16 (s : World) (family : Family) (id : Nat) : Option (Nat × World) := do
  let (x,t) ← AsyncPromiseTry.invoke s family [] (.exit false (.promise id))
  return (x.cap.dest,t)

def draftSame (s : World) (id : Nat) : Option (Nat × World) := do
  let (r,t) := AsyncPromiseTry.call s [] (.exit false (.promise id))
  let .fulfilled v := r | none
  PromiseMethod.immediate t false v

theorem draft_reuses (s : World) (id : Nat) :
    draftSame s id = some (id,s.log (.argumentCount 0)) := rfl

theorem edition16_wraps {s t : World} {family : Family} {source returned : Nat}
    (prior : source < s.tasks.fresh) (fresh : s.claimed.contains s.nextPair = false)
    (native : s.methods = []) (done : edition16 s family source = some (returned,t)) :
    returned = s.tasks.fresh ∧ returned ≠ source ∧
    t.tasks.lookup returned = some (.pending []) ∧
    t.tasks.queue = s.tasks.queue ++ [PromiseMethod.deferredJob returned (.promise source) .builtin] ∧
    ∀ later, t.attempt s.fresh later = some t := by
  unfold edition16 at done
  obtain ⟨⟨x,u⟩,ran,done⟩ := Async.bind_some done
  cases done
  obtain ⟨w,called,cap,_,_,_,attempt⟩ := AsyncPromiseTry.invoke_iff.mp ran
  have result : x.returned = .fulfilled (.promise source) := (congrArg Prod.fst called).symm
  have state : w = s.allocate.log (.argumentCount 0) := (congrArg Prod.snd called).symm
  subst w
  rw [cap,result] at attempt
  let a := s.allocate.log (.argumentCount 0)
  have neq : Async.Value.promise source ≠ .promise s.fresh.dest := by
    intro eq
    exact Nat.ne_of_lt prior (Async.Value.promise.inj eq)
  have get : a.getThen (.promise source) = .callable .builtin := by
    unfold World.getThen
    have methods : a.methods = [] := native
    rw [methods]
    rfl
  obtain ⟨v,step,untouched,queued,_,once⟩ := PromiseMethod.callable_then
    (s := a) (cap := s.fresh) (m := .builtin) fresh rfl neq get
  rw [attempt] at step
  cases step
  rw [cap]
  exact ⟨rfl,Nat.ne_of_gt prior,untouched.trans s.tasks.allocated,queued,once⟩

inductive Revision where
  | edition16
  | draft

inductive Phase where
  | assimilate | forward | other
  deriving Repr

def phase : Job → Phase
  | (.assimilate ..,_) => .assimilate
  | (.forward ..,_) => .forward
  | _ => .other

structure Evidence where
  source : Nat
  returned : Nat
  immediateCount : Nat
  pending : Bool
  queued : Nat
  phases : List Phase
  finalCount : Nat
  allFulfilled : Bool
  deriving Repr

def pending (s : World) (id : Nat) : Bool :=
  match s.tasks.lookup id with
  | some (.pending []) => true
  | _ => false

def fulfilled (s : World) (id : Nat) : Bool :=
  match s.tasks.lookup id with
  | some (.settled r) => decide (r = Async.unitResult)
  | _ => false

def run (revision : Revision) (owner : Family) : Option Evidence := do
  let (source,s) ← PromiseMethod.immediate AsyncPromiseTry.initial false Async.undef
  guard (owner.instanceOf owner)
  let (returned,t) ← match revision with
    | .edition16 => edition16 s owner source
    | .draft => draftSame s source
  let (jobs,u) ← AsyncPromiseTry.tape PromiseMethod.engine t 2
  return ⟨source,returned,t.tasks.fresh,pending t returned,t.tasks.queue.length,jobs.map phase,
    u.tasks.fresh,(List.range u.tasks.fresh).all (fulfilled u)⟩

theorem revision16 (owner : Family) :
    run .edition16 owner = some ⟨0,1,2,true,1,[.assimilate,.forward],3,true⟩ := by
  cases owner <;> rfl

theorem revisionDraft (owner : Family) :
    run .draft owner = some ⟨0,0,1,false,0,[],1,true⟩ := by
  cases owner <;> rfl

def accepted (revision : Revision) (k : Family) :=
  (run revision k).any fun out => out.returned == out.source && out.allFulfilled

theorem contrast (k : Family) : accepted .edition16 k = false ∧ accepted .draft k = true := by
  unfold accepted
  rw [revision16,revisionDraft]
  exact ⟨rfl,rfl⟩

open PromiseMethod (take)

def read : AsyncPromiseTry.Reader Family := fun ts => do
  let (k,name,ts) := match AsyncPromiseTry.subclass ts with
    | some rest => (Family.sub,"SubPromise",rest)
    | none => (Family.base,"Promise",ts)
  let ts ← take [.word "var",.word "sentinel",.eq,.word name,.dot,
    .word "resolve",.lp,.rp,.semi] ts
  let ts ← match k with
    | .base => some ts
    | .sub => take [.word "assert",.lp,.word "sentinel",.word "instanceof",
        .word name,.rp,.semi] ts
  let ts ← AsyncPromiseTry.openTry k (← take [.word "var",.word "returnValue",.eq] ts)
  let ts ← AsyncPromiseTry.afterReturn ts
  let ts ← take [.word "sentinel",.semi,.rc,.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "returnValue",.comma,.word "sentinel",.rp,.semi] ts
  return (k,ts)

def Difference (strict : Bool) (effective : String) (k : Family) : Prop :=
  ∃ ts, LexedWith lexAll strict effective ts ∧ read ts = some (k,[]) ∧
    accepted .edition16 k = false ∧ accepted .draft k = true

theorem difference {src header body : String} {ts : Tokens} {owner : Family}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : read ts = some (owner,[])) (strict : Bool) :
    Difference strict (JsProof.Test262.script strict src) owner :=
  ⟨ts,lexedWith lexAll bind comment lex strict,parsed,contrast owner⟩

end JsProof.Test262.PromiseTry.Boundary
