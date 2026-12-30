import ObjectIntlLocaleAbrupt
import ObjectIntlLocaleList

/-!
Abrupt paths through ToObject, LengthOfArrayLike, element validation,
immediate String input, and one- and two-element input arrays. A String
is put into a newly allocated dense array before capturing the length.
Check each projected row against an independently supplied error class.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Locales
open Values (Text)
open ArrayCallback.Dense (base buffer)

inductive Input where
  | nullValue
  | effect (k : Length.Kind)
  | symbolLength
  | element (v : Value)
  | direct (s : Text)
  | singleton (s : Text)
  | second (s : Text)
  deriving Repr

/-- Rebase only the discarded array identities. No row checks another
row's objects. An overlapping identity in a different projection is local. -/
def Input.value : Input → Value
  | .nullValue => .primitive .null
  | .effect _ | .symbolLength => .object 5
  | .direct s => text s
  | _ => .object 20

def Input.check (e : Error) : Input → Bool
  | .nullValue | .symbolLength => decide (e = .type)
  | .effect _ => decide (e = .custom)
  | .element v => decide (e = .type) && excluded v
  | .direct tag | .singleton tag | .second tag => decide (e = .range) && malformed tag

def Promoted (s : Text) :=
  ∀ {S : Type} (call : Calls S) (h : Heap S) (p : Option ObjectId),
    let a := buffer p [text s]
    let (id,post) := h.allocate a
    h.node id = none ∧ post.node id = some a ∧ Walk call post id 1 .range

theorem Invalid.direct {s} (bad : Invalid s) : Promoted s := by
  intro S call h p
  let a := buffer p [text s]
  exact ⟨Heap.allocate_fresh h a,Heap.node_allocate h a,bad.one.walk call (Heap.node_allocate h a)⟩

inductive Fails : Input → Error → Prop where
  | null : (∀ {S : Type} (call : Calls S) (h : Heap S),
      ArraySearch.toObject (base call) h (.primitive .null) = some (.typeError,h)) →
      Fails .nullValue .type
  | length {k} : Length.Thrown k → Fails (.effect k) .custom
  | sym : (Length.obtainLength Length.symbolic =
      some (.typeError,Length.log Length.symbolic Length.first)) → Fails .symbolLength .type
  | element {v} : ArrayFails [v] .type → Fails (.element v) .type
  | direct {s} : Promoted s → Fails (.direct s) .range
  | singleton {s} : ArrayFails [text s] .range → Fails (.singleton s) .range
  | second {s} : ArrayFails [text english,text s] .range → Fails (.second s) .range

theorem Input.checked {x : Input} {e} (ok : x.check e = true) : Fails x e := by
  cases x with
  | nullValue =>
    have eq : e = .type := of_decide_eq_true ok
    exact eq.symm ▸ Fails.null (fun _ _ => rfl)
  | effect k =>
    have eq : e = .custom := of_decide_eq_true ok
    exact eq.symm ▸ Fails.length (Length.thrown k)
  | symbolLength =>
    have eq : e = .type := of_decide_eq_true ok
    exact eq.symm ▸ Fails.sym Length.symbol_type.2.2
  | element v =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.symm ▸ Fails.element (wrong ok.2)
  | direct s =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.symm ▸ Fails.direct (invalid ok.2).direct
  | singleton s =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.symm ▸ Fails.singleton (invalid ok.2).one
  | second s =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.symm ▸ Fails.second (invalid ok.2).two

end JsProof.Objects.Intl.Locales
