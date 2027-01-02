import JModelYieldRelation

/-!
For arbitrary primitive values sent by next, direct yield writes them into the binding. Delegated yield forwards them instead and writes the inner iterator's final value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RelationClient
open Test262 YieldControl
open YieldRelation (StoreData create get nextFn observe initial Ran pair results)
open GeneratorMeta (V unpack)
open Values (Datum)

def commands (a b c : Datum) (x y : V) : List YieldRelation.Step :=
  [⟨a,⟨GeneratorMeta.flag false,GeneratorMeta.flag true,.undef⟩⟩,
   ⟨b,⟨GeneratorMeta.flag false,GeneratorMeta.flag false,x⟩⟩,
   ⟨c,⟨GeneratorMeta.flag true,.undef,y⟩⟩]

def Three (strict star : Bool) (a b c : Datum) (x y : V) (forwards : List (List V)) :=
  ∃ s t, initial strict star [⟨star,.hit⟩,⟨star,.miss⟩] = some s ∧
    Part client s (commands a b c x y) t ∧ t.store.forwards = forwards

theorem extracted {a b c : Datum} {x y : V} {strict star : Bool} {forwards : List (List V)}
    (run : pair strict star (.primitive a) (.primitive b) (.primitive c) =
      some (results x y,forwards)) :
    Three strict star a b c x y forwards := by
  obtain ⟨s,init,ok⟩ := unpack run
  obtain ⟨⟨_,t⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨_,u⟩,second,ok⟩ := unpack ok
  obtain ⟨⟨_,v⟩,third,ok⟩ := unpack ok
  cases ok
  obtain ⟨⟨i,_⟩,f,more⟩ := unpack first
  obtain ⟨_,fx,eq⟩ := unpack more
  cases eq
  obtain ⟨⟨j,_⟩,g,more⟩ := unpack second
  obtain ⟨_,gy,eq⟩ := unpack more
  cases eq
  obtain ⟨⟨k,endState⟩,h,more⟩ := unpack third
  obtain ⟨_,hz,eq⟩ := unpack more
  cases eq
  refine ⟨s,v,init,?_,rfl⟩
  unfold Part commands
  apply (cons client.protocol.fits).mpr
  refine ⟨i,_,YieldRelation.sent f,decide_eq_true_iff.mpr fx,?_⟩
  apply (cons client.protocol.fits).mpr
  refine ⟨j,_,YieldRelation.sent g,decide_eq_true_iff.mpr gy,?_⟩
  apply (cons client.protocol.fits).mpr
  exact ⟨k,_,YieldRelation.sent h,decide_eq_true_iff.mpr hz,execution.mpr .done⟩

theorem direct (strict : Bool) (a b c : Datum) :
    Three strict false a b c (.primitive b) (.primitive c) [] :=
  extracted (YieldRelation.basic strict _ _ _)

theorem forward (strict : Bool) (a b c : Datum) :
    Three strict true a b c .undef .undef [[.undef,.primitive b],[.undef,.primitive c]] :=
  extracted (YieldRelation.star strict _ _ _)

end JsProof.JSCert.Registered.RelationClient
