import Test262SmStrictReceiverFrames

/-!
Function.prototype.call and bind belong to the call target chain. For a primitive method the temporary lookup object is distinct from any wrapper later supplied to a lenient target.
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


structure Scope where
  functions : List Target := []
  aliases : List Target := []
  obj : Bool := false

def Argument.value (s : Scope) : Argument → Option V
  | .literal v => some (.primitive v)
  | .global => some (.object SmStrictReceiver.global)
  | .object => if s.obj then some (.object objectId) else none

def resolves (h : Store) (i : Nat) (k : Key) (v : V) (method : Nat) : Option Unit := do
  let (.normal y,_) ← get calls h i k v 4 | none
  guard (decide (y = .object method))

theorem resolved {h i k v m} (ok : resolves h i k v m = some ()) :
    Get calls h i k v 4 (.normal (.object m),h) := by
  obtain ⟨⟨r,t⟩,found,ok⟩ := unpack ok
  cases r with
  | normal y =>
    have eq : y = .object m := of_decide_eq_true (guarded ok)
    cases eq
    obtain ⟨hit,a,b⟩ := get_iff.mpr found
    cases fixed b
    exact ⟨_,a,b⟩
  | _ => cases ok

def via (m : Bool) (h : Store) (f : Target) (x : V) (bound : Bool) : Option (V × Store) := do
  resolves h f.id (key (if bound then "bind" else "call")) (.object f.id) (if bound then 24 else 23)
  recv m h f x (if bound then .bound else .explicit)

def Dispatched (m : Bool) (h : Store) (f : Target) (x : V) (bound : Bool)
    (y : V) (t : Store) :=
  Get calls h f.id (key (if bound then "bind" else "call")) (.object f.id) 4
     (.normal (.object (if bound then 24 else 23)),h) ∧
  invoke m h f x (if bound then .bound else .explicit) = some (.normal y,t) ∧
  Frame m h x y t

theorem dispatched {m h f x b y t} (ok : via m h f x b = some (y,t)) :
    Dispatched m h f x b y t := by
  obtain ⟨⟨⟩,access,called⟩ := unpack ok
  exact ⟨resolved access,invoke_iff.mpr (recv_iff.mp called),recv_iff.mp called⟩

-- GetValue of the property reference boxes the base for lookup only.
-- The receiver of [[Get]] and the actual argument of OrdinaryCallBindThis
-- are both the original primitive. A non-strict body can rebox it.
def send (m : Bool) (h : Store) (f : Target) (x : V) : Option (V × Store) := do
  let (.normal i,u) ← box h x | none
  resolves u i (key f.name) x f.id
  recv m u f x .direct

structure Method (m : Bool) (h : Store) (f : Target) (x y : V) (t : Store)
    (i : Nat) (o : Object) (u : Store) : Prop where
  shape : Assign.wrapper proto x = some o
  fresh : h.node i = none
  value : u.node i = some o
  retained : ∀ j a, h.node j = some a → u.node j = some a
  lookup : Get calls u i (key f.name) x 4 (.normal (.object f.id),u)
  entry : Frame m u x y t

theorem sent {m h f x y t} (ok : send m h f x = some (y,t)) :
    ∃ i o u, Method m h f x y t i o u := by
  obtain ⟨⟨c,u⟩,made,ok⟩ := unpack ok
  cases c with
  | normal i =>
    obtain ⟨⟨⟩,access,entry⟩ := unpack ok
    obtain ⟨j,o,shape,eq,fresh,seen,_,old⟩ := Assign.freshBox_effect made
    have e : i = j := Completion.normal.inj eq
    cases e
    exact ⟨i,o,u,shape,fresh,seen,old,resolved access,recv_iff.mp entry⟩
  | _ => cases ok

theorem Method.reboxed {h f x y t i o u}
    (ok : Method false h f x y t i o u) (can : ArrayCallback.boxable x = true) :
    ∃ j, y = .object j ∧ i ≠ j ∧ t.node j = some o := by
  obtain ⟨j,p,eq,sp,unseen,seen⟩ := ok.entry.fresh can
  cases Option.some.inj (ok.shape.symm.trans sp)
  refine ⟨j,eq,?_,seen⟩
  intro e
  cases e
  rw [ok.value] at unseen
  cases unseen

end JsProof.Test262.SmStrictReceiver
