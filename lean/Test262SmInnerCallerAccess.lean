import Test262SmInnerCallerRead
import Test262CallerPolicyLookup
import Test262AsyncPromise

/-!
Projecting restricted caller as a real inherited accessor. The two nonstandard policies use different projections of the same async application stack. No extension is inferred from the specification alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmInnerCaller
open Objects
open CallerPolicy (Policy Answer Frame Stack Kind localStrict)
open FunctionAccess (property poison receiver Log Store)
open GeneratorMeta (V)

inductive Host where
  | standard | conceal | reveal
  deriving Repr, DecidableEq

def Host.policy : Host → Policy
  | .standard => .thrower
  | _ => .active

def Host.frames (host : Host) (strict : Bool) : Stack :=
  match host with
  | .conceal => []
  | _ => [⟨.named,strict⟩]

def kind (script : Bool) : CallerPolicy.Kind := if script then .strict else .sloppy

def query (host : Host) (script directive : Bool) : Answer :=
  host.policy.query (kind script) (host.frames (localStrict script directive))

theorem disclosure {host script own} :
    query host script own = .disclosed ↔ host = .reveal ∧ script = false ∧ own = false := by
  cases host <;> cases script <;> cases own <;> decide

theorem no_strict (host : Host) (script own : Bool)
    (strict : localStrict script own = true) : query host script own ≠ .disclosed := by
  intro shown
  obtain ⟨_,rfl,rfl⟩ := disclosure.mp shown
  cases strict

theorem strict_reader (host : Host) (own : Bool) : query host true own = .exception :=
  (CallerPolicy.getter_blocked ..).2

theorem throws_iff (host : Host) (script own : Bool) :
    query host script own = .exception ↔ script = true ∨ host = .standard := by
  cases host <;> cases script <;> cases own <;> decide

-- Slots 8 and 9 project different, same-named async function objects.
-- Slot 10 is their common prototype. The caller getter only observes g.
def heap (host : Host) (log : Log) : Store :=
  ⟨[{}, FunctionAccess.parent host.policy.layout,
    FunctionAccess.thrower,FunctionAccess.thrower,FunctionAccess.thrower,FunctionAccess.thrower,
    FunctionAccess.active (.ordinary "g"),FunctionAccess.prototype (.ordinary "g"),
    GeneratorMeta.fn 10 "f" 0,GeneratorMeta.fn 10 "f" 0,{ prototype := some 1 }],log⟩

theorem search (host : Host) (log : Log) :
    Search (heap host log) 6 (property .caller) 2 (some ⟨1,poison host.policy.layout .caller⟩) :=
  .parent rfl (FunctionAccess.absence (.ordinary "g") .caller).1 rfl
    (.own rfl (FunctionAccess.inherited _ _).1)

theorem distinct (host : Host) (log : Log) :
    (heap host log).node 8 = some (GeneratorMeta.fn 10 "f" 0) ∧
    (heap host log).node 9 = some (GeneratorMeta.fn 10 "f" 0) ∧
    Properties.same (.object 8) (.object 9) = false := ⟨rfl,rfl,rfl⟩

def result (ref : Nat) : Answer → Objects.Completion V
  | .disclosed => .normal (.object ref)
  | a => a.completion

def getter (a : Answer) (ref : Nat) : Calls Log := fun id r args h =>
  (result ref a,{h with extra := h.extra ++ [(id,r,args)]})

def Access (host : Host) (script own : Bool) (ref : Nat) (log : Log) :=
  Get (getter (query host script own) ref) (heap host log) 6 (property .caller) receiver 2
    (result ref (query host script own),heap host (host.policy.tick log))

theorem accessed (host : Host) (script own : Bool) (ref : Nat) (log : Log) :
    Access host script own ref log := ⟨_,search ..,.getter⟩

theorem shared (log : Log) :
    Get FunctionAccess.invoke (heap .standard log) 6 (property .caller) receiver 2
      (.typeError,heap .standard (Policy.thrower.tick log)) :=
  ⟨_,search ..,.getter⟩

theorem recorded (host : Host) (log : Log) :
    (heap host (host.policy.tick log)).nodes = (heap host log).nodes ∧
    (heap host (host.policy.tick log)).extra =
      log ++ [((host.policy.layout.getter .caller).id,.object 6,[])] :=
  ⟨rfl,rfl⟩

end JsProof.Test262.SmInnerCaller
