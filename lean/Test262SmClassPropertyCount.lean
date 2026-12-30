import Test262SmClassPropertyRead
import Test262SmClassMembersInstall
import Test262SmSuperUpdateLaw
import ObjectUpdateProperty
import ObjectBoundForward
import ObjectHasInstance

/-!
Static installation uses the inherited function prototype and creates a nonconstructor method. The closed call model binds a strict object receiver and updates its hits field through a single reference. The instance test reads Function's inherited well-known symbol method and walks the prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassProperty
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

open SmSuperAccess (constant hooks)
open SmSuperUpdate (arithmetic sum)

def hasInstance : Key := .symbol 0

def functionRealm : Store :=
  let proto := (FunctionNew.functionParent.put (key "bind") (.data (.object 4) true false true)).put
      hasInstance (.data (.object 5) false false false)
  let t := FunctionNew.start.setNode 1 proto
  ⟨t.nodes ++ [fn 1 "bind" 1,fn 1 "[Symbol.hasInstance]" 1],()⟩

def pair := TargetSuper.fresh TargetSuper.origin "X" 0 functionRealm

theorem fresh_pair : functionRealm.node 6 = none ∧ functionRealm.node 7 = none ∧
    pair.node 6 = some (TargetSuper.proto (some 0) 7) ∧
    pair.node 7 = some (TargetSuper.constructor "X" 0 1 6) := by
  obtain ⟨a,b,c,d,_⟩ := TargetSuper.materialized TargetSuper.origin "X" 0 functionRealm
  exact ⟨a,b,c,d⟩

-- Only use the shared installer for the property and function metadata.
def slot : SmClassMembers.Entry := ⟨true,.method,"count",.empty⟩

def inc (i : Nat) := Update.Property.actions arithmetic sum hooks true
    (constant (.object i)) (constant (str "hits"))

def beforeInc : Update.Operation := ⟨.inc,.before⟩

def count : BoundForward.Call Unit := fun h f self args => do
  guard (f = 8 ∧ args = [])
  let .object i := self | none
  Update.run (inc i) beforeInc h

def checked (run : Option (Outcome Unit V)) (expected : Nat) : Option Store := do
  let (.normal v,t) ← run | none
  guard (HarnessSelf.equal v (num expected))
  pure t

def Counted (i : Nat) (h : Store) (n : Nat) (t : Store) :=
  Update.Executes (inc i) beforeInc h (.normal (num n),t)

theorem counted_iff {i h n t} :
    checked (count h 8 (.object i) []) n = some t ↔ Counted i h n t := by
  change checked (Update.run (inc i) beforeInc h) n = some t ↔ _
  constructor
  · intro ok
    obtain ⟨⟨r,u⟩,hit,ok⟩ := unpack ok
    cases r with
    | normal v =>
      obtain ⟨_,equal,done⟩ := unpack ok
      cases (HarnessSelf.same_iff _ _).mp (guarded equal)
      cases done
      exact Update.run_iff.mp hit
    | _ => cases ok
  · intro ok
    exact repack (Update.run_iff.mpr ok) (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl)

theorem Counted.receiver {i h n t} (ok : Counted i h n t) :
    ∃ v read old converted,
      Get deny h i (key "hits") (.object i) h.nodes.length (.normal v,read) ∧
      Objects.Compound.Converted arithmetic .sub read v (.normal old,converted) ∧
      Update.adjust sum .inc old = some (num n) ∧
      Objects.Compound.Property.Written hooks true converted (.object i,key "hits")
        (num n) (.normal (),t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,read,conv,adj,put,eq⟩ :=
    Update.Property.same_reference ok
  cases a
  cases b
  cases c
  cases d
  change _ = num n at eq
  cases eq
  exact ⟨_,_,_,_,read,conv,adj,put⟩

def instanceOps : HasInstance.Ops Unit where
  callable _ i := decide (i = 3)
  target _ _ := none
  delegate _ _ _ := none
  prototype := TargetSuper.inherited
  walk := HasInstance.ordinaryWalk

def instanceCheck (h : Store) : Option Unit := do
  let () ← verify h 7 "count" (.object 8)
  let .object 5 ← Indexed.read h 3 hasInstance | none
  let (.normal true,_) ← HasInstance.run instanceOps h (.object 3) (.object 8) | none
  pure ()

def InstanceChecked (h : Store) :=
  Indexed.read h 7 (key "count") = some (.object 8) ∧
  Indexed.read h 3 hasInstance = some (.object 5) ∧
  ∃ t, HasInstance.ResultOf instanceOps h (.object 3) (.object 8) (.normal true,t)

theorem instance_iff {h} : instanceCheck h = some () ↔ InstanceChecked h := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,method,ok⟩ := unpack ok
    obtain ⟨v,hook,ok⟩ := unpack ok
    split at ok <;> try cases ok
    obtain ⟨⟨out,t⟩,hit,ok⟩ := unpack ok
    cases out with
    | normal b =>
      cases b with
      | true => exact ⟨verify_iff.mp method,hook,t,HasInstance.run_iff.mp hit⟩
      | false => cases ok
    | _ => cases ok
  · rintro ⟨method,hook,_,hit⟩
    exact repack (verify_iff.mpr method) (repack hook (repack (HasInstance.run_iff.mpr hit) rfl))

end JsProof.Test262.SmClassProperty
