import ObjectKeyedInsert

/-!
The receiver check agrees with RequireInternalSlot. A weak key must
be holdable before the computed variant checks its callback, including
when the table already has an entry. Strong keys cannot fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Insert
variable {S : Type} {ops : Methods S} {s t : S} {q : Request}
  {o : Owner} {i : ObjectId} {xs : Table} {k v : Value} {r : Response S}

def slots (ops : Methods S) (s : S) : Slots := fun j => (ops.table s j).map Prod.fst

def Target (ops : Methods S) (s : S) (o : Owner) (receiver : Value)
    (i : ObjectId) (xs : Table) :=
  receiver = .object i ∧ ops.table s i = some (o.kind,xs)

def acceptedKey (ops : Methods S) (s : S) (q : Request) :=
  keyFor (ops.reg s) q.owner.kind q.key

theorem locate_iff : locate ops s o v = some (i,xs) ↔ Target ops s o v i xs := by
  constructor
  · intro ok
    cases v with
    | object j =>
      obtain ⟨⟨b,_⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      by_cases h : b = o.kind
      · rw [h] at found;exact ⟨rfl,found⟩
      · rw [decide_eq_false h] at eq;cases eq
    | _ => cases ok
  · rintro ⟨rfl,found⟩
    rw [locate,found]
    change ((do guard (decide (o.kind = o.kind));pure (i,xs)) : Option (ObjectId × Table)) = _
    rw [decide_eq_true rfl];rfl

theorem locate_none :
    locate ops s o v = none ↔ ¬ HasSlot (slots ops s) o.kind v := by
  constructor
  · rintro no ⟨j,rfl,brand⟩
    unfold slots at brand
    cases found : ops.table s j with
    | none => rw [found] at brand;cases brand
    | some pair =>
      obtain ⟨b,xs⟩ := pair
      rw [found] at brand
      have equal : b = o.kind := Option.some.inj brand
      rw [equal] at found
      rw [locate_iff.mpr ⟨rfl,found⟩] at no
      cases no
  · intro no
    cases hit : locate ops s o v with
    | none => rfl
    | some z =>
      obtain ⟨i,xs⟩ := z
      obtain ⟨self,found⟩ := locate_iff.mp hit
      exact False.elim (no ⟨i,self,by rw [slots,found];rfl⟩)

theorem strong (owner : q.owner = .map) :
    acceptedKey ops s q = some (canonical q.key) := by
  rw [acceptedKey,owner];rfl

theorem weak (owner : q.owner = .weakMap) :
    acceptedKey ops s q = some k ↔ eligible (ops.reg s) q.key = true ∧ q.key = k := by
  rw [acceptedKey,owner];exact weak_key rfl

theorem unchecked_weak (owner : q.owner = .weakMap) (no : eligible (ops.reg s) q.key = false) :
    acceptedKey ops s q = none := by
  rw [acceptedKey,owner,keyFor,allowed,no];rfl

theorem validation :
    validate ops s q =
      match acceptedKey ops s q with
      | none => .fail .weakKey
      | some k => if usable ops s q then .use k else .fail .callback := by
  unfold validate
  cases owner : q.owner with
  | map => rw [strong owner]
  | weakMap =>
    cases h : eligible (ops.reg s) q.key with
    | false => rw [unchecked_weak owner h];rfl
    | true => rw [(weak owner).mpr ⟨h,rfl⟩];rfl

theorem receiver_first (no : ¬ HasSlot (slots ops s) q.owner.kind q.receiver) :
    run ops s q = some (error s .receiver) := by
  rw [run,locate_none.mpr no]

theorem weak_key_first (target : Target ops s q.owner q.receiver i xs)
    (owner : q.owner = .weakMap) (no : eligible (ops.reg s) q.key = false) :
    run ops s q = some (error s .weakKey) := by
  rw [run,locate_iff.mpr target,validation,unchecked_weak owner no]

theorem callback_before_lookup (target : Target ops s q.owner q.receiver i xs)
    (key : acceptedKey ops s q = some k) (computed : q.op = .computed)
    (no : ops.callable s q.argument = false) :
    run ops s q = some (error s .callback) := by
  rw [run,locate_iff.mpr target,validation,key,usable,computed,no];rfl

end Insert

end JsProof.Objects.Keyed
