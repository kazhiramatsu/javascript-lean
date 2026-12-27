import Test262ClassElementsSyntax
import ObjectKeys

/-!
Object.keys and Object.getOwnPropertyNames for ordinary objects.
Filter the same integer-index-first, stable own-key sequence in both
operations. Private elements inhabit a different table.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

def visible (o : Object) (onlyEnumerable : Bool) (name : Text) : Bool :=
  !onlyEnumerable || (o.own (.string name)).any Descriptor.enumerable

def collect (o : Object) (onlyEnumerable : Bool) : List Key → List Datum
  | [] => []
  | .symbol _ :: rest => collect o onlyEnumerable rest
  | .string name :: rest =>
    let others := collect o onlyEnumerable rest
    if visible o onlyEnumerable name then .text name :: others else others

def names (o : Object) (onlyEnumerable : Bool) : List Datum :=
  collect o onlyEnumerable o.ownKeys

theorem collect_iff (o : Object) (only : Bool) (name : Text) (ks : List Key) :
    Datum.text name ∈ collect o only ks ↔
      Key.string name ∈ ks ∧ visible o only name = true := by
  induction ks with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | cons k ks rest =>
    cases k with
    | symbol id =>
      rw [collect,rest,List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left (by intro e; cases e),h.2⟩⟩
    | string current =>
      rw [collect,List.mem_cons]
      cases hit : visible o only current with
      | false =>
        change Datum.text name ∈ collect o only ks ↔ _
        rw [rest]
        constructor
        · exact fun h => ⟨.inr h.1,h.2⟩
        · rintro ⟨equal|later,ok⟩
          · cases equal
            rw [hit] at ok
            cases ok
          · exact ⟨later,ok⟩
      | true =>
        change Datum.text name ∈ Datum.text current :: collect o only ks ↔ _
        rw [List.mem_cons,rest]
        constructor
        · rintro (equal|later)
          · cases equal; exact ⟨.inl rfl,hit⟩
          · exact ⟨.inr later.1,later.2⟩
        · rintro ⟨equal|later,ok⟩
          · cases equal; exact .inl rfl
          · exact .inr ⟨later,ok⟩

theorem names_iff (o : Object) (only : Bool) (name : Text) :
    Datum.text name ∈ names o only ↔
      ∃ d, o.own (.string name) = some d ∧ (only = false ∨ d.enumerable = true) := by
  rw [names,collect_iff,Object.mem_ownKeys,visible]
  cases desc : o.own (.string name) with
  | none =>
    constructor
    · intro h; cases h.1
    · rintro ⟨_,e,_⟩; cases e
  | some d =>
    cases only with
    | false =>
      exact ⟨fun _ => ⟨d,rfl,.inl rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
    | true =>
      constructor
      · intro h; exact ⟨d,rfl,.inr h.2⟩
      · rintro ⟨e,same,ok⟩
        cases same
        exact ⟨rfl,ok.resolve_left (by decide)⟩

theorem order (o : Object) (only : Bool) :
    ∃ ks, names o only = collect o only ks ∧
      ks.Pairwise (fun a b => a.rank ≤ b.rank) ∧
      (∀ rank, ks.filter (fun k => decide (k.rank = rank)) =
        o.creationOrder.filter (fun k => decide (k.rank = rank))) :=
  ⟨o.ownKeys,rfl,o.ownKeys_sorted,o.ownKeys_stable⟩

def enumerate (h : Store) (id : ObjectId) (only : Bool) : Option (List Datum) :=
  (h.node id).map fun o => names o only

theorem private_invisible (h : Store) (a : Address) (s : Slot) (id : ObjectId) (only : Bool) :
    enumerate (putSlot h a s) id only = enumerate h id only := rfl

theorem private_field_invisible {receiver owner name init v h next}
    (ok : defineField receiver owner ⟨name,true,init⟩ v h = some (.normal (),next))
    (id : ObjectId) (only : Bool) : enumerate next id only = enumerate h id only := by
  change some (install h ⟨receiver,owner,name⟩ (.field v)) = _ at ok
  rw [install] at ok
  cases found : findSlot h ⟨receiver,owner,name⟩ with
  | none => rw [found] at ok; cases ok; exact private_invisible _ _ _ _ _
  | some s => rw [found] at ok; cases ok

end JsProof.Test262.Classes.Elements
