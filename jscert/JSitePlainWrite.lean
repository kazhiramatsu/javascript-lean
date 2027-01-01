import JSitePlainRead

/-! Heap-guard outputs. Equalities in a successful guard determine a
    unique state after modification. We do not assume that output free. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem callFound (s : State) (x : E .t_value) (v : E (.opt .t_call))
    (h : holds (F.callable_3 s x v)) (p : Free s.val) : Free v.val :=
  matched (xs:=[s.val,x.val,v.val]) (k:="callable")
    (a:=callSlot s.val x.val) r142 rfl h (p.callSlot _)

def attributeTest (u : T) (key : Key) (d : T) : Bool :=
  match u with
  | .obj o => opt T.attr (o.own key) == d
  | _ => false

theorem fromTest {u d : T} {k : Key} (p : Free u)
    (test : attributeTest u k d = true) : Free d := by
  cases u with
  | obj o =>
    rw [Free] at p
    rw [attributeTest,T.beq_iff] at test
    rw [← test]
    cases e : o.own k with
    | none => trivial
    | some a => exact (Free.wrap (x:=.attr a) (by rw [Free]; exact p k a e))
  | _ => cases test

set_option backward.match.sparseCases true in
theorem tested (s l : T) (k : List Nat) (v : T) :
    heapOps "object_property" [s,l,units k,v] =
      some (flag (attributeTest ((getObj s l).atN 0) (.string k) v)) := by
  change (match (getObj s l).atN 0 with
      | .obj o => some (flag (opt T.attr (o.own (.string k)) == v))
      | _ => some no) = some (flag (attributeTest ((getObj s l).atN 0) (.string k) v))
  cases (getObj s l).atN 0 <;> rfl

theorem propertyFound (s : State) (l : E .t_object_loc)
    (k : E .t_string) (d : E (.opt .t_attributes))
    (h : holds (F.object_property_4 s l k d)) (p : Free s.val) : Free d.val := by
  have ok := Site.inputs "object_property" [s.val,l.val,k.val,d.val] (Site.positive h)
  obtain ⟨u,eq⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ok)))
  have test : compute {} "object_property" [s.val,l.val,k.val,d.val] =
      some (flag (attributeTest ((getObj s.val l.val).atN 0) (.string u) d.val)) := by
    rw [eq]
    unfold compute
    rw [tested]
    rfl
  exact fromTest ((p.getObj _).part 0) (((Arguments.accepts r356 test).mp h).2)

theorem changed {k : String} {xs : List T} {s l v t : T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some (flag (v.ok && store s l v == t)))
    (h : op {} k xs = yes) (p : Free s) (q : Free l) (a : Free v) : Free t := by
  have found := ((Arguments.accepts r eq).mp h).2
  rw [← (T.beq_iff _ _).mp (Bool.and_eq_true _ _ |>.mp found).2]
  exact p.store q a

theorem changedSlot (b : E .t_bool) (s : State) (l : E .t_object_loc) (t : State)
    (h : holds (F.object_heap_set_extensible_4 b s l t)) (p : Free s.val) : Free t.val := by
  have ok := Site.inputs "object_heap_set_extensible" [b.val,s.val,l.val,t.val] (Site.positive h)
  obtain ⟨i,ei⟩ := Stored.typed l.property (Site.first (Site.rest (Site.rest ok)))
  exact changed (k:="object_heap_set_extensible") (xs:=[b.val,s.val,l.val,t.val])
    (s:=s.val) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => {o with extensible:=b.val == yes})
    r348 rfl h p (by rw [ei]; trivial) ((p.getObj _).modify fun _ good => good)

theorem erased (s : State) (l : E .t_object_loc) (k : E .t_string) (t : State)
    (h : holds (F.object_rem_property_4 s l k t)) (p : Free s.val) : Free t.val := by
  have ok := Site.inputs "object_rem_property" [s.val,l.val,k.val,t.val] (Site.positive h)
  obtain ⟨i,ei⟩ := Stored.typed l.property (Site.first (Site.rest ok))
  obtain ⟨u,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ok)))
  exact changed (k:="object_rem_property") (xs:=[s.val,l.val,k.val,t.val])
    (s:=s.val) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => o.erase (.string u))
    r360 (by rw [ek]; rfl) h p (by rw [ei]; trivial)
      ((p.getObj _).modify fun _ good => good.erase _)

theorem written (s : State) (l : E .t_object_loc) (k : E .t_string)
    (d : E .t_attributes) (t : State)
    (h : holds (F.object_set_property_5 s l k d t)) (p : Free s.val) (q : Free d.val) : Free t.val := by
  have ok := Site.inputs "object_set_property" [s.val,l.val,k.val,d.val,t.val] (Site.positive h)
  obtain ⟨i,ei⟩ := Stored.typed l.property (Site.first (Site.rest ok))
  obtain ⟨u,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ok)))
  obtain ⟨a,ea⟩ := Stored.typed d.property (Site.first (Site.rest (Site.rest (Site.rest ok))))
  rw [ea,Free] at q
  exact changed (k:="object_set_property") (xs:=[s.val,l.val,k.val,d.val,t.val])
    (s:=s.val) (l:=l.val) (v:=modify (getObj s.val l.val) fun o => o.put (.string u) a)
    r364 (by rw [ek,ea]; rfl) h p (by rw [ei]; trivial)
      ((p.getObj _).modify fun _ good => good.put _ q)

end JsProof.JSCert.Typed.NoSymbols
