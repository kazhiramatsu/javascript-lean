import Test262ProtoRealmWorld

/-!
Binding effects and newTarget identity. Each successful comparison must
observe the result just bound at this instruction. Repeated assignments
replace only initialized result variables or a reserved destination.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem lookup_new (x : String) (l : Bool) (s : Slot) (tail : List Entry) :
    lookupName x (⟨x,l,s⟩::tail) = some ⟨x,l,s⟩ := by
  rw [lookupName,ite_eq_left rfl]

theorem saved {x result entries out}
    (ok : save x result entries = some out) :
    ∃ l, lookupName x out = some ⟨x,l,.product result⟩ := by
  induction entries generalizing out with
  | nil => cases ok
  | cons e es ih =>
    rw [save] at ok
    by_cases same : x = e.name
    · subst x
      rw [ite_eq_left rfl] at ok
      cases slot : e.slot <;> rw [slot] at ok <;> cases ok <;>
        exact ⟨e.lexical,lookup_new _ _ _ _⟩
    · rw [ite_eq_right same] at ok
      obtain ⟨rest,new,ok⟩ := unpack ok
      cases ok
      obtain ⟨l,hit⟩ := ih new
      exact ⟨l,by rw [lookupName,ite_eq_right same]; exact hit⟩

theorem bound {h : World} {dest x result t} (ok : h.bind dest x result = some t) :
    t.get x = some (.product result) ∧ t.next = h.next + 1 ∧
      t.created = h.created ∧ t.actor = h.actor := by
  cases dest with
  | create lexical =>
    rw [World.bind] at ok
    obtain ⟨u,applied,ok⟩ := unpack ok
    cases ok
    change h.add x lexical (.product result) = some u at applied
    rw [World.add] at applied
    obtain ⟨_,_,applied⟩ := unpack applied
    cases applied
    refine ⟨?_,rfl,rfl,rfl⟩
    change (lookupName x (⟨x,lexical,.product result⟩::h.entries)).map Entry.slot = _
    rw [lookup_new]
    rfl
  | overwrite =>
    rw [World.bind] at ok
    obtain ⟨u,applied,ok⟩ := unpack ok
    cases ok
    cases stored : save x result h.entries with
    | none => rw [stored] at applied; cases applied
    | some entries =>
      rw [stored] at applied
      cases applied
      obtain ⟨l,hit⟩ := saved stored
      refine ⟨?_,rfl,rfl,rfl⟩
      change (lookupName x entries).map Entry.slot = _
      rw [hit]
      rfl

theorem select_unique_call {a next p product} (ok : Constructed a next p product) :
    construct a next p = product := by
  cases ok with
  | result selected =>
    let unused : Calls Unit := fun _ _ _ h => (.typeError,h)
    have eq := (select_iff unused).mpr (selected unused)
    rw [construct,eq]

theorem plain_iff {a next p product} :
    construct a next p = product ↔ Constructed a next p product := by
  constructor
  · intro eq
    subst product
    exact constructed
  · exact select_unique_call
end JsProof.Test262.ProtoRealm
