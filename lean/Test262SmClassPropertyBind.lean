import Test262SmClassPropertyCount
import ObjectBoundMetadataRules
import Test262SmClassPropertyBinding

/-!
Create and invoke one bound function after calling the same method via the constructor. Binding performs the length and name operations on a fresh function. The wrapper discards any call-site receiver. Both independent counters are read back after invocation.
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

def object (x : Experiment) : Object :=
  {prototype:=some 0,properties:=[(key "hits",.fresh (num x.captured))]}

def closure (recv : Nat) : BoundForward.Binding := ⟨8,.object recv,[]⟩

def create (x : Experiment) (h : Store) : Option Store := do
  let () ← verify h 7 "count" (.object 8)
  let () ← verify h 8 "bind" (.object 4)
  let (i,a) := h.allocate (object x)
  let (.normal id,b) ← BoundMetadata.bind deny 8 0 a | none
  let () ← verify b id "length" (num 0)
  let () ← verify b id "name" (str "bound count")
  let t ← checked ((closure i).invoke count b .undef []) x.bound
  let () ← verify t i "hits" (num x.bound)
  let () ← verify t 7 "hits" (num x.direct)
  pure t

structure Captured (x : Experiment) (h t : Store) : Prop where
  method : Indexed.read h 7 (key "count") = some (.object 8)
  bind : Indexed.read h 8 (key "bind") = some (.object 4)
  allocated : let (i,a) := h.allocate (object x)
              ∃ id b, BoundMetadata.Bound deny 8 0 a (.normal id,b) ∧
                Indexed.read b id (key "length") = some (num 0) ∧
                Indexed.read b id (key "name") = some (str "bound count") ∧
                Counted i b x.bound t
  captured : Indexed.read t h.nodes.length (key "hits") = some (num x.bound)
  original : Indexed.read t 7 (key "hits") = some (num x.direct)

theorem create_iff {x h t} : create x h = some t ↔ Captured x h t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,method,ok⟩ := unpack ok
    obtain ⟨⟨⟩,target,ok⟩ := unpack ok
    obtain ⟨⟨r,b⟩,bound,ok⟩ := unpack ok
    cases r with
    | normal id =>
      obtain ⟨⟨⟩,len,ok⟩ := unpack ok
      obtain ⟨⟨⟩,name,ok⟩ := unpack ok
      obtain ⟨_,called,ok⟩ := unpack ok
      obtain ⟨⟨⟩,after,ok⟩ := unpack ok
      obtain ⟨⟨⟩,original,done⟩ := unpack ok
      cases done
      exact ⟨verify_iff.mp method,verify_iff.mp target,
        ⟨id,b,BoundMetadata.bind_iff.mp bound,verify_iff.mp len,verify_iff.mp name,
          counted_iff.mp called⟩,verify_iff.mp after,verify_iff.mp original⟩
    | _ => cases ok
  · rintro ⟨method,target,⟨_,_,bound,len,name,called⟩,after,original⟩
    exact repack (verify_iff.mpr method) (repack (verify_iff.mpr target)
        (repack (BoundMetadata.bind_iff.mpr bound) (repack (verify_iff.mpr len)
        (repack (verify_iff.mpr name) (repack (counted_iff.mpr called)
        (repack (verify_iff.mpr after) (repack (verify_iff.mpr original) rfl)))))))

theorem Captured.forwards {x h t} (ok : Captured x h t) :
    let (i,a) := h.allocate (object x)
    ∃ b, BoundMetadata.Bound deny 8 0 a (.normal a.nodes.length,b) ∧
      ∀ self, (closure i).invoke count b self [] = some (.normal (num x.bound),t) := by
  obtain ⟨id,b,bound,_,_,called⟩ := ok.allocated
  cases (BoundMetadata.normal bound).1
  exact ⟨b,bound,fun _ => BoundForward.forwarded.mpr (Update.run_iff.mpr called)⟩

def start (x : Experiment) : Option Store := do
  let s ← SmClassMembers.place 6 ⟨pair,[]⟩ slot
  let (.normal _,h) ← SmSuperOnce.body (key "hits") (num x.init) 7 s.heap | none
  let () ← verify h 7 "count" (.object 8)
  checked (count h 8 (.object 7) []) x.direct

def Started (x : Experiment) (u : Store) :=
  ∃ s h, SmClassMembers.Placed 6 ⟨pair,[]⟩ slot s ∧
    SmSuperOnce.Write (key "hits") (num x.init) s.heap 7 h ∧
    Indexed.read h 7 (key "count") = some (.object 8) ∧ Counted 7 h x.direct u

theorem start_iff {x u} : start x = some u ↔ Started x u := by
  constructor
  · intro ok
    obtain ⟨s,install,ok⟩ := unpack ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    obtain ⟨h,put,rfl⟩ := SmSuperOnce.body_iff.mp hit
    obtain ⟨⟨⟩,test,ok⟩ := unpack ok
    exact ⟨s,h,SmClassMembers.place_iff.mp install,put,verify_iff.mp test,counted_iff.mp ok⟩
  · rintro ⟨_,_,install,put,test,called⟩
    exact repack (SmClassMembers.place_iff.mpr install) (repack
      (SmSuperOnce.body_iff.mpr ⟨_,put,rfl⟩) (repack (verify_iff.mpr test) (counted_iff.mpr called)))

def run (x : Experiment) : Option Store := do
  let h ← start x
  let () ← instanceCheck h
  let () ← verify h 7 "count" (.object 8)
  let () ← verify h 8 "length" (num x.length)
  create x h

def Round (x : Experiment) (t : Store) :=
  ∃ h, Started x h ∧ InstanceChecked h ∧
    Indexed.read h 7 (key "count") = some (.object 8) ∧
    Indexed.read h 8 (key "length") = some (num x.length) ∧ Captured x h t

theorem round_iff {x t} : run x = some t ↔ Round x t := by
  constructor
  · intro ok
    obtain ⟨h,enter,ok⟩ := unpack ok
    obtain ⟨⟨⟩,instanceOK,ok⟩ := unpack ok
    obtain ⟨⟨⟩,test,ok⟩ := unpack ok
    obtain ⟨⟨⟩,length,ok⟩ := unpack ok
    exact ⟨h,start_iff.mp enter,instance_iff.mp instanceOK,verify_iff.mp test,
      verify_iff.mp length,create_iff.mp ok⟩
  · rintro ⟨_,enter,instanceOK,test,length,ok⟩
    exact repack (start_iff.mpr enter) (repack (instance_iff.mpr instanceOK)
      (repack (verify_iff.mpr test) (repack (verify_iff.mpr length) (create_iff.mpr ok))))

end JsProof.Test262.SmClassProperty
