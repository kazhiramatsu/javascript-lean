import Test262RegExpGroupViewRealm

/-! Relate actual, successful exec calls to the selected spans.
The groups object persists through the optional indices phase.
Its own-key order agrees with the newly allocated positions map. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView
open Objects
open Values (Text)
open RegExpTracks (Hit Term Selected)
open RegExpNames (groups Built)
open RegExpTrack (Invoked Instance)
open RegExpSteps (ops)
open StringScripts (World)
open RegExpUnit (groupsKey)
open RegExpIndices (key)

def Associated (h : World) (arr dictionary : Object) :=
  ∃ i j positions fields,
    arr.own key = some (.fresh (.object i)) ∧ h.node i = some positions ∧
    positions.own groupsKey = some (.fresh (.object j)) ∧ h.node j = some fields ∧
    fields.prototype = none ∧ fields.creationOrder = dictionary.creationOrder ∧
    fields.ownKeys = dictionary.ownKeys

def Captures (h : World) (i : ObjectId) (s : Text) (p : Term) (a : Hit) (d : Bool) :=
  let dictionary := groups (a.view s).stop p.names
  ∃ arr j, h.node i = some arr ∧ arr.own groupsKey = some (.fresh (.object j)) ∧
    h.node j = some dictionary ∧ (d = true → Associated h arr dictionary)

theorem recorded {p : Term} {a : Hit} (names : RegExpNames.hasNames p.names = true)
    (base : Built ops.arrayPrototype s p.names h (some (a.view s)) (.normal (some i),u))
    (indices : extra d ops.arrayPrototype s p.names a i u = some t) :
    Captures t i s p a d := by
  cases base with
  | anonymous no => rw [names] at no;cases no
  | @named _ j _ _ _ _ _ _ distinct _ _ array dictionary properties =>
    cases d with
    | false =>
      have eq : u = t := extra_iff.mp indices
      subst t
      exact ⟨_,j,array,properties.group,dictionary,fun no => by cases no⟩
    | true =>
      have linked : RegExpGroupPositions.Attached ops.arrayPrototype s p.names a i u t :=
        extra_iff.mp indices
      obtain ⟨o,positions,fields,atI,ready,objectA,link,objectG,null,order,keys⟩ := linked.visible
      rw [array] at atI
      cases atI
      refine ⟨_,j,ready,?_,linked.frame dictionary distinct.symm,?_⟩
      · rw [Object.own_put_other _ (by decide),properties.group]
      · intro _
        exact ⟨_,_,positions,fields,Object.own_put ..,objectA,link,objectG,null,
          order.trans (RegExpGroupPositions.text_order _ _).symm,keys⟩

theorem delivered {x : Instance} (named : RegExpNames.hasNames x.body.names = true)
    (done : Invoked (extra d) x h s (some i) t) :
    ∃ a, Selected s x.body (some a) ∧ Captures t i s x.body a d := by
  cases done.executed.2 with
  | normal _ converted =>
    cases converted with
    | normal _ written =>
      cases written with
      | hit selection _ base added => exact ⟨_,selection,recorded named base added⟩

end JsProof.Test262.RegExpGroupView
