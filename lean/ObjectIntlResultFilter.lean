import ObjectIntlResultEnumerable
import ObjectIntlResultNames

/-!
ECMA-402 §§16.3.2, 17.3.2. Compare the ordinary Reflect.ownKeys
snapshot with the dense literal filtered by HasProperty. The argument
covers any populated subset of an ordered table and any property
payloads. Inherited matches are excluded only on the literal's keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralOrder
open Values (Text)
open ResultTable
variable {S : Type} {ks : Names} {fill : Payload} {present : Text → Bool}
  {h : Heap S} {i : ObjectId} {parent : Object}

theorem prototype (fill : Payload) (o : Object) :
    (write fill o ks).prototype = o.prototype := by
  induction ks generalizing o with
  | nil => rfl
  | cons x xs ih => rw [write,ih]; rfl

theorem absent {k : Text} (miss : k ∉ ks) (fill : Payload) :
    (result fill ks).own (.string k) = none := by
  have aux (o : Object) : (write fill o ks).own (.string k) = o.own (.string k) := by
    induction ks generalizing o with
    | nil => rfl
    | cons x xs ih =>
      have ne : Key.string k ≠ Key.string x := fun e => miss (Key.string.inj e ▸ .head _)
      rw [write,ih (fun mem => miss (.tail _ mem)),Object.own_put_other _ ne]
  exact aux { prototype := some 0 }

/-- Dense filter with one ordinary lookup per source index.
    Even the entries not copied to the result have a complete search. -/
inductive Filter (h : Heap S) (i : ObjectId) (fill : Payload) :
    Nat → Names → Nat → Names → Prop where
  | done : Filter h i fill pos [] out []
  | skip : Search h i (.string k) 2 none →
      Filter h i fill (pos+1) tail out ws →
      Filter h i fill pos (k::tail) out ws
  | take : Search h i (.string k) 2 (some ⟨i,.fresh (fill k)⟩) →
      Filter h i fill (pos+1) tail (out+1) ws →
      Filter h i fill pos (k::tail) out (k::ws)

theorem filtered (installed : h.node i = some (result fill (ks.filter present)))
    (proto : h.node 0 = some parent) (root : parent.prototype = none)
    (disjoint : ∀ k ∈ ks, parent.own (.string k) = none) :
    Filter h i fill 0 ks 0 (ks.filter present) := by
  have walk (xs : Names) (pos out : Nat) (sub : ∀ k ∈ xs, k ∈ ks) :
      Filter h i fill pos xs out (xs.filter present) := by
    induction xs generalizing pos out with
    | nil => exact .done
    | cons k xs ih =>
      have mem := sub k (.head _)
      have later : ∀ x ∈ xs, x ∈ ks := fun x hit => sub x (.tail _ hit)
      cases still : present k with
      | true =>
        rw [List.filter_cons_of_pos still]
        exact .take (.own installed (own (List.mem_filter.mpr ⟨mem,still⟩) _)) (ih _ _ later)
      | false =>
        rw [List.filter_cons_of_neg (by rw [still];decide)]
        have miss : k ∉ ks.filter present := by
          intro bad
          have eq := (List.mem_filter.mp bad).2
          rw [still] at eq
          cases eq
        exact .skip (.parent installed (absent miss _) (prototype _ _)
          (.missing proto (disjoint _ mem) root)) (ih _ _ later)
  exact walk ks 0 0 (fun _ mem => mem)

structure Compared (h : Heap S) (i : ObjectId) (fill : Payload)
    (all actual : Names) : Prop where
  reflected : (result fill actual).ownKeys = actual.map Key.string
  own : h.node i = some (result fill actual)
  selected : Filter h i fill 0 all 0 actual
  fits : actual.length ≤ Arrays.maxLength

theorem compare (ok : Good ks)
    (installed : h.node i = some (result fill (ks.filter present)))
    (proto : h.node 0 = some parent) (root : parent.prototype = none)
    (disjoint : ∀ k ∈ ks, parent.own (.string k) = none) :
    Compared h i fill ks (ks.filter present) :=
  ⟨(ok.filter present).keys fill,installed,filtered installed proto root disjoint,
    (ok.filter present).fits⟩

end JsProof.Objects.Intl.PluralOrder
