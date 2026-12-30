import Test262SmClassPropertyRead
import Test262SmSuperOnceBase
import Test262SmSuperAccessRealm

/-!
The computed field reads the initialized global after allocating the right-hand object. Only own string data is admitted, excluding the special object literal __proto__ form. Write the retrieved value through the global binding before the assertion.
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

def declarations : Object :=
  {prototype:=some 0,properties:=[(key "key",.data .undef true true false),
    (key "foo",.data .undef true true false)]}

def initial := (FunctionNew.start.allocate declarations).2

def Destructure.literal (x : Destructure) : Object :=
  {prototype:=some 0,properties:=[(key x.field,.fresh (.primitive (.text x.data)))]}

def setVar (h : Store) (name : String) (v : V) : Option Store := do
  let (.normal _,t) ← SmSuperOnce.body (key name) v 4 h | none
  pure t

theorem set_iff {h name v t} :
    setVar h name v = some t ↔ SmSuperOnce.Write (key name) v h 4 t := by
  constructor
  · intro ok
    obtain ⟨_,hit,done⟩ := unpack ok
    obtain ⟨_,write,rfl⟩ := SmSuperOnce.body_iff.mp hit
    cases done
    exact write
  · intro ok
    exact repack (SmSuperOnce.body_iff.mpr ⟨_,ok,rfl⟩) rfl

def bind (x : Destructure) : Option Store := do
  let a ← setVar initial "key" (.primitive (.text x.wanted))
  let (i,t) := a.allocate x.literal
  let k ← Indexed.read t 4 (key "key")
  let (.normal field,u) ← Objects.Compound.Property.key SmSuperAccess.hooks t k | none
  guard (decide (field = key x.field))
  let v ← Indexed.read u i field
  let z ← setVar u "foo" v
  let () ← verify z 4 "foo" (.primitive (.text x.expected))
  pure z

def Bound (x : Destructure) (z : Store) :=
  ∃ a, SmSuperOnce.Write (key "key") (.primitive (.text x.wanted)) initial 4 a ∧
    let (i,t) := a.allocate x.literal
    ∃ k u v, Indexed.read t 4 (key "key") = some k ∧
      Objects.Compound.Property.key SmSuperAccess.hooks t k = some (.normal (key x.field),u) ∧
      Indexed.read u i (key x.field) = some v ∧ SmSuperOnce.Write (key "foo") v u 4 z ∧
      Indexed.read z 4 (key "foo") = some (.primitive (.text x.expected))

theorem bind_iff {x z} : bind x = some z ↔ Bound x z := by
  constructor
  · intro ok
    obtain ⟨a,keyWrite,ok⟩ := unpack ok
    obtain ⟨k,seen,ok⟩ := unpack ok
    obtain ⟨⟨r,u⟩,select,ok⟩ := unpack ok
    cases r with
    | normal field =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases of_decide_eq_true (guarded eq)
      obtain ⟨v,read,ok⟩ := unpack ok
      obtain ⟨_,put,ok⟩ := unpack ok
      obtain ⟨⟨⟩,test,done⟩ := unpack ok
      cases done
      exact ⟨a,set_iff.mp keyWrite,k,u,v,seen,select,read,set_iff.mp put,verify_iff.mp test⟩
    | _ => cases ok
  · rintro ⟨_,keyWrite,_,_,_,seen,select,read,put,test⟩
    exact repack (set_iff.mpr keyWrite) (repack seen (repack select
      (repack (held (decide_eq_true rfl)) (repack read (repack (set_iff.mpr put)
        (repack (verify_iff.mpr test) rfl))))))

theorem Bound.readback {x z} (ran : Bound x z) :
    Get deny z 4 (key "foo") (.object 4) z.nodes.length
      (.normal (.primitive (.text x.expected)),z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,test⟩ := ran
  exact Indexed.get_data test deny

end JsProof.Test262.SmClassProperty
