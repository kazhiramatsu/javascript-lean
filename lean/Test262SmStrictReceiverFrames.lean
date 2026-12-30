import Test262SmStrictReceiverRealm

/-!
OrdinaryCallBindThis is applied at each callee entry. A method reference and a bound thisArgument are passed through the shared forwarding rules. Construction supplies the freshly created object. Immediate named recursion re-enters with undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictReceiver
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.ArrayCallback (bindThis BindsThis bindThis_iff boxable)

def enter (strict : Bool) : FunctionDispatch.Invoke Unit := fun h _ x _ => do
  let (self,t) ← bindThis box global strict h x
  pure (.normal self,t)

def bound (f : Target) (x : V) : BoundForward.Binding := ⟨f.id,x,[]⟩

inductive Route where | direct | explicit | bound

def invoke (strict : Bool) (h : Store) (f : Target) (arg : V) :
    Route → Option (Outcome Unit V)
  | .direct => enter strict h f.id arg []
  | .explicit => FunctionDispatch.run (fun _ _ => true) (fun _ _ => none)
      (enter strict) h arg (.call []) (.object f.id)
  | .bound => (bound f arg).invoke (enter strict) h .undef []

theorem bound_receiver (m h f x other) :
    (bound f x).invoke (enter m) h other [] = invoke m h f x .bound :=
  BoundForward.ignores _ _ _ other .undef _

def Frame (strict : Bool) (h : Store) (x self : V) (t : Store) :=
  BindsThis box global h strict x self t

theorem invoke_iff {m h f x r self t} :
    invoke m h f x r = some (.normal self,t) ↔ Frame m h x self t := by
  have eq : invoke m h f x r = enter m h f.id x [] := by cases r <;> rfl
  rw [eq]
  constructor
  · intro ok
    obtain ⟨⟨a,u⟩,hit,ok⟩ := unpack ok
    cases ok
    exact bindThis_iff.mp hit
  · intro ok
    exact repack (bindThis_iff.mpr ok) rfl

theorem Frame.exact {h x y t} (ok : Frame true h x y t) : y = x ∧ t = h := by
  cases ok
  exact ⟨rfl,rfl⟩

theorem Frame.fresh {h x y t} (ok : Frame false h x y t) (can : boxable x = true) :
    ∃ j o, y = .object j ∧ Assign.wrapper proto x = some o ∧
       h.node j = none ∧ t.node j = some o := by
  obtain ⟨j,o,y,desc,old,seen,_⟩ := ArrayCallback.wrapper_fresh can ok
  exact ⟨j,o,y,desc,old,seen⟩

def recv (m : Bool) (h : Store) (f : Target) (x : V) (r : Route) : Option (V × Store) := do
  let (.normal self,t) ← invoke m h f x r | none
  pure (self,t)

theorem recv_iff {m h f x r y t} :
    recv m h f x r = some (y,t) ↔ Frame m h x y t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,done,ok⟩ := unpack ok
    cases c with
    | normal => cases ok;exact invoke_iff.mp done
    | _ => cases ok
  · intro ok
    rw [recv,(invoke_iff (f:=f) (r:=r)).mpr ok];rfl

def recur (m : Bool) (h : Store) (f : Target) : Option (V × Store) := do
  let (_,u) ← recv m h f .undef .direct
  recv m u f .undef .direct

theorem recurs {m h f y t} (ok : recur m h f = some (y,t)) :
    ∃ outer u, Frame m h .undef outer u ∧ Frame m u .undef y t ∧
      y = (if m then .undef else .object global) ∧ t = h := by
  obtain ⟨⟨x,u⟩,a,b⟩ := unpack ok
  refine ⟨x,u,recv_iff.mp a,recv_iff.mp b,?_⟩
  cases m <;> cases recv_iff.mp a <;> cases recv_iff.mp b <;>
    first | exact ⟨rfl,rfl⟩ | contradiction

def body (strict : Bool) : BaseCall.Body Unit := fun i h => enter strict h 0 (.object i) []

def construct (m : Bool) (h : Store) (f : Target) : Option (V × Store) := do
  let (.normal j,t) ← BaseCall.run constructors (body m) f.id h | none
  pure (.object j,t)

theorem constructed {m h f y t} (ok : construct m h f = some (y,t)) :
    ∃ i, y = .object i ∧ ConstructorRealm.Created constructors f.id h (.normal i,t) ∧
      Frame m t y y t ∧ BaseCall.Called constructors (body m) f.id h (.normal i,t) := by
  obtain ⟨⟨r,u⟩,done,ok⟩ := unpack ok
  cases r with
  | normal i =>
    cases ok
    obtain ⟨j,s,x,made,called,selected⟩ := BaseCall.normal_iff.mp done
    have id : body m j s = some (.normal (.object j),s) := by cases m <;> rfl
    rw [id] at called
    cases called
    cases selected
    exact ⟨_,rfl,made,bindThis_iff.mp ArrayCallback.object_this,BaseCall.run_iff.mp done⟩
  | _ => cases ok

end JsProof.Test262.SmStrictReceiver
