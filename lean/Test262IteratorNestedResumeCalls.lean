import Test262IteratorNestedResumeTable

/-! The flag is assigned before assert.throws invokes its arrow. The
caught case continues with a new slot lookup on the pair, using the
original callback input. In the uncaught case the error leaves the
callback and is handled by the lazy helper's close rules. For this
uncaught path the marker is a private trace bit, invisible to JS. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorNestedResume
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response stuck)
open IteratorClosure (on)
open IteratorInputs (callback)

def bit := "<nested-resume>"

def mark (h : Memory) (b : Bool) := IteratorTrace.setLocal h bit true (on b)

def flag (h : Memory) := IteratorTrace.localValue h bit

theorem visible (h : Memory) (b : Bool) : flag (mark h b) = some (on b) := by
  change (((bit,true,on b) :: (IteratorTrace.data h).locals).lookup bit).bind
    (fun item => some item.2) = some (on b)
  rw [List.lookup_cons,show (bit == bit) = true from rfl]
  rfl

def checkedAttempt (id : ObjectId) (n : Nat) (x : Number) (h : Memory) : Option Memory := do
  if x.strictEqual (.ofNat n) then
    let (.typeError,t) ← nested (mark h true) id | none
    return t
  else return h

theorem caught {id n x h t} (test : x.strictEqual (.ofNat n) = true)
    (ok : checkedAttempt id n x h = some t) :
    t = mark h true ∧ flag t = some (on true) ∧
    Rejected (mark h true) id (.typeError,t) := by
  rw [checkedAttempt,ite_eq_left test] at ok
  obtain ⟨_,called,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    cases rest
    have hit := rejected called
    have same := congrArg Prod.snd hit.2.2.2.1
    exact ⟨same,(congrArg flag same).trans (visible _ _),hit⟩
  · cases rest

theorem untouched {id n x h} (test : x.strictEqual (.ofNat n) = false) :
    checkedAttempt id n x h = some h := by rw [checkedAttempt,test]; rfl

def apply (r : Row) (trigger : Option Nat) (id : ObjectId) (x : Number) (h : Memory) :
    Option Response :=
  match trigger,r.route,r.entry.fallback with
  | none,none,none => nested (mark h true) id
  | some n,some route,some code => do
    let t ← checkedAttempt id n x h
    guard (index t route.pair 1 route.second)
    return IteratorTrace.callback t (.primitive (.number x)) (.plain code)
  | _,_,_ => none

theorem continues {m code a route n id x h out}
    (ok : apply ⟨⟨m,some code⟩,a,some route⟩ (some n) id x h = some out) :
    ∃ t, checkedAttempt id n x h = some t ∧ index t route.pair 1 route.second = true ∧
      out = IteratorTrace.callback t (.primitive (.number x)) (.plain code) := by
  simp only [apply] at ok
  obtain ⟨t,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,ran,guarded read,(Option.some.inj done).symm⟩

theorem escapes {m a id x h out}
    (ok : apply ⟨⟨m,none⟩,a,none⟩ none id x h = some out) :
    Rejected (mark h true) id out := rejected ok

def call (r : Row) (trigger : Option Nat) (id : ObjectId) : Calls Cell := fun fn self args h =>
  if fn = callback then
    match self,args with
    | .primitive .undef,[.primitive (.number x),.primitive (.number _)] =>
      (apply r trigger id x h).getD (stuck h)
    | _,_ => stuck h
  else IteratorInputs.hooks.call fn self args h

def hooks (r : Row) (trigger : Option Nat) (id : ObjectId) : Assignment.Closing.Hooks Cell :=
  ⟨call r trigger id,IteratorInputs.hooks.callable⟩

end JsProof.Test262.IteratorNestedResume
