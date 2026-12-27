import Test262YieldDelegateRules

/-!
Structured control for synchronous generators. A continuation accepts a normal, throw or return request at the exact yield where its body suspended. Effects, requests and completion records are distinct. There is no dynamic execution budget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

abbrev V := Objects.Value
abbrev Method := YieldDelegate.Method
abbrev Request := YieldDelegate.Request

inductive Exit where
  | normal
  | returned (value : V)
  | thrown (reason : V)
  deriving Repr

def Exit.overrideBy (prior : Exit) : Exit → Exit
  | .normal => prior
  | .returned v => .returned v
  | .thrown e => .thrown e

def injected (q : Request) : Exit :=
  match q.method with
  | .next => .normal
  | .leave => .returned q.value
  | .raise => .thrown q.value

inductive Flow (χ : Type) where
  | stop (r : Exit)
  | pause (v : V) (resume : Request → Flow χ)
  | perform (op : χ) (next : V → Flow χ)

variable {χ S : Type}

def Flow.onExit (after : Exit → Flow χ) : Flow χ → Flow χ
  | .stop r => after r
  | .pause v k => .pause v (fun q => (k q).onExit after)
  | .perform op k => .perform op (fun v => (k v).onExit after)

def Flow.followedBy (body tail : Flow χ) : Flow χ :=
  body.onExit fun r => match r with
    | .normal => tail
    | _ => .stop r

def Flow.cleanup (body : Flow χ) (pending : Exit) : Flow χ :=
  body.onExit fun done => .stop (pending.overrideBy done)

def Flow.caught (handler : Option (V → Flow χ)) (outcome : Exit) : Flow χ :=
  match handler,outcome with
  | some recover,.thrown e => recover e
  | _,_ => .stop outcome

def Flow.protect (body : Flow χ) (handler : Option (V → Flow χ)) (cleanup : Flow χ) : Flow χ :=
  body.onExit fun r => (Flow.caught handler r).onExit cleanup.cleanup

def Flow.yieldValue (v : V) : Flow χ := .pause v fun q => .stop (injected q)

abbrev Host (χ S : Type) := S → χ → Option (V × S)
abbrev Events (χ : Type) := List (χ × V)

inductive End (χ : Type) where
  | stopped (r : Exit)
  | suspended (v : V) (resume : Request → Flow χ)

structure Receipt (χ S : Type) where
  outcome : End χ
  state : S
  events : Events χ

def Receipt.before (op : χ) (v : V) (r : Receipt χ S) : Receipt χ S :=
  {r with events := (op,v) :: r.events}

def drive (host : Host χ S) : Flow χ → S → Option (Receipt χ S)
  | .stop r,h => some ⟨.stopped r,h,[]⟩
  | .pause v k,h => some ⟨.suspended v k,h,[]⟩
  | .perform op k,h => do
    let (v,t) ← host h op
    let done ← drive host (k v) t
    return done.before op v

inductive Trace (host : Host χ S) : Flow χ → S → Receipt χ S → Prop where
  | stop : Trace host (.stop r) h ⟨.stopped r,h,[]⟩
  | pause : Trace host (.pause v k) h ⟨.suspended v k,h,[]⟩
  | step {k : V → Flow χ} : host h op = some (v,t) → Trace host (k v) t out →
      Trace host (.perform op k) h (out.before op v)

theorem repack {m : Option α} {k : α → Option β} {r x}
    (left : m = some x) (right : k x = some r) : (m >>= k) = some r := by
  rw [left]
  exact right

theorem drive_sound {host : Host χ S} {body h r} (ok : drive host body h = some r) :
    Trace host body h r := by
  induction body generalizing h r with
  | stop => cases ok; exact .stop
  | pause => cases ok; exact .pause
  | perform op k ih =>
    rw [drive] at ok
    obtain ⟨⟨v,t⟩,did,ok⟩ := YieldDelegate.unpack ok
    obtain ⟨out,ran,ok⟩ := YieldDelegate.unpack ok
    cases ok
    exact .step did (ih v ran)

theorem Trace.run {host : Host χ S} {body h r} (tr : Trace host body h r) :
    drive host body h = some r := by
  induction tr with
  | stop | pause => rfl
  | step did _ ih =>
    rw [drive]
    refine repack did ?_
    exact repack ih rfl

theorem trace_iff {host : Host χ S} {body h r} :
    drive host body h = some r ↔ Trace host body h r :=
  ⟨drive_sound,Trace.run⟩

theorem Trace.unique {host : Host χ S} {body h a b}
    (left : Trace host body h a) (right : Trace host body h b) : a = b :=
  Option.some.inj (left.run.symm.trans right.run)
end JsProof.Test262.GeneratorControl
