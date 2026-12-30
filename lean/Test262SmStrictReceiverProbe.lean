import Test262SmStrictReceiverMethod

/-!
Resolve each assertion in the current scope. Ordinary invocation, bound forwarding, named recursion, primitive lookup and base construction retain separate witnesses. The type test reads the resulting heap.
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


def applyPath (s : Scope) (m : Bool) (h : Store) (f : Target) : Path → Option (V × Store)
  | .viaCall a => do via m h f (← a.value s) false
  | .viaBind a => do via m h f (← a.value s) true
  | .method a computed => do
    guard (!computed || s.aliases.contains f)
    send m h f (← a.value s)
  | .recursive => recur m h f
  | .construct => construct m h f

inductive Entry (s : Scope) (m : Bool) (h : Store) (f : Target) : Path → V → Store → Prop
  | call : a.value s = some x → Dispatched m h f x false y t → Entry s m h f (.viaCall a) y t
  | bind : a.value s = some x → Dispatched m h f x true y t → Entry s m h f (.viaBind a) y t
  | method : (!computed || s.aliases.contains f) = true → a.value s = some x →
      Method m h f x y t i o u → Entry s m h f (.method a computed) y t
  | recursive : Frame m h .undef x u → Frame m u .undef y t →
      y = (if m then .undef else .object global) → t = h → Entry s m h f .recursive y t
  | construct : ConstructorRealm.Created constructors f.id h (.normal i,t) →
      Frame m t (.object i) (.object i) t →
      BaseCall.Called constructors (body m) f.id h (.normal i,t) →
      Entry s m h f .construct (.object i) t

theorem entered {s m h f path y t} (ok : applyPath s m h f path = some (y,t)) :
    Entry s m h f path y t := by
  cases path with
  | viaCall =>
    obtain ⟨_,arg,ok⟩ := unpack ok
    exact .call arg (dispatched ok)
  | viaBind =>
    obtain ⟨_,arg,ok⟩ := unpack ok
    exact .bind arg (dispatched ok)
  | method =>
    obtain ⟨_,alias,ok⟩ := unpack ok
    obtain ⟨_,arg,ok⟩ := unpack ok
    obtain ⟨_,_,_,ok⟩ := sent ok
    exact .method (guarded alias) arg ok
  | recursive =>
    obtain ⟨_,_,a,b,c,d⟩ := recurs ok
    exact .recursive a b c d
  | construct =>
    obtain ⟨_,rfl,made,frame,run⟩ := constructed ok
    exact .construct made frame run

def result (f : Target) (y : V) := if f == .negative then flag (!GeneratorMeta.truth y) else y

def inspect (outer : Bool) (s : Scope) (h : Store) (o : Observation) : Option Store := do
  guard (s.functions.contains o.target)
  let (y,t) ← applyPath s (o.target.mode outer) h o.target o.path
  let v ← instanceTest t (result o.target y) o.relation
  let expected ← o.expected.value s
  guard (decide (v = expected))
  pure t

structure Checked (outer : Bool) (s : Scope) (h : Store) (o : Observation)
    (t : Store) (y v : V) : Prop where
  declared : s.functions.contains o.target = true
  frame : Entry s (o.target.mode outer) h o.target o.path y t
  checked : Observed t (result o.target y) o.relation v
  same : o.expected.value s = some v

theorem checked {outer s h o t} (ok : inspect outer s h o = some t) :
    ∃ y v, Checked outer s h o t y v := by
  obtain ⟨_,fn,ok⟩ := unpack ok
  obtain ⟨⟨y,u⟩,run,ok⟩ := unpack ok
  obtain ⟨v,view,ok⟩ := unpack ok
  obtain ⟨x,want,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  cases ok
  have same : v = x := of_decide_eq_true (guarded eq)
  cases same
  exact ⟨_,_,guarded fn,entered run,observed view,want⟩

end JsProof.Test262.SmStrictReceiver
