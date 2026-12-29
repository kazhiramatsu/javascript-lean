import Test262DescriptorBagChild

/-! The property bag is enumerated once. Each descriptor is inspected
in the current state. A skipped key makes no call. A visible accessor
runs with the original receiver, and its ordinary result is converted
before the next key. No target property is installed until collection
has succeeded. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects
open Objects.Properties (Fields Collects extract toDescriptor collect DefinesMany Writes)

theorem hidden {h : Store} {src o k d} (node : h.node src = some o)
    (own : o.own k = some d) (skip : d.enumerable = false) (fuel : Nat) (rest : List Key) :
    collect hooks fuel h src (k :: rest) = collect hooks fuel h src rest := by
  rw [collect,Properties.ignores_hidden node own skip]

theorem converted_entry {h : Store} {src o k fn setter c test body result fuel fields t}
    (node : h.node src = some o) (own : o.own k = some (.accessor (some fn) setter true c))
    (known : h.extra.getters.lookup fn = some ⟨some test,body⟩)
    (seen : observe h (.object src) test = some result)
    (ok : extract hooks fuel h src k = some (.normal (some fields),t)) :
    let event : Event := ⟨fn,.object src,[],some result⟩
    let out := produce (record h event) body
    out.2.extra.events = event :: h.extra.events ∧ out.2.extra.result = result ∧
    ∃ v, out.1 = .normal v ∧ toDescriptor hooks out.2 fuel v = some (.normal fields,t) := by
  have got := observed_getter (args := []) known seen
  obtain ⟨obj,d,v,mid,present,field,_,read,converted⟩ := Properties.extracted ok
  rw [node] at present
  cases present
  rw [own] at field
  cases field
  have called := read_iff.mp read
  change invoke fn (.object src) [] h = (.normal v,mid) at called
  rw [got.1] at called
  have info := produce_log (record h ⟨fn,.object src,[],some result⟩) body
  refine ⟨info.1,info.2,v,?_⟩
  rw [called]
  exact ⟨rfl,converted⟩

structure Plan where
  origin : Origin
  items : List Item
  extension : Option (List Item)
  deriving Lean.ToExpr, Repr

def transfer (p : Plan) : Option Store := do
  let h ← setup p.origin.slot (initial p.origin) p.items
  let (src,t) ← prepareSource h p.origin.slot p.extension
  let (.normal (.object i),out) ← Properties.defineProperties hooks t t.nodes.length target src | none
  guard (i == target)
  return out

def Transferred (p : Plan) (out : Store) :=
  ∃ h src t, Installed p.origin.slot (initial p.origin) p.items h ∧
    Source h p.origin.slot p.extension (src,t) ∧
    DefinesMany hooks t t.nodes.length target src (.normal (.object target),out)

theorem transfer_iff {p out} : transfer p = some out ↔ Transferred p out := by
  unfold transfer
  constructor
  · intro ok
    obtain ⟨h,built,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨src,t⟩,prepared,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,z⟩,applied,tail⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | throwValue | typeError => cases tail
    | normal v =>
      cases v with
      | symbol | primitive => cases tail
      | object i =>
        obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp tail
        cases eq
        cases Nat.eq_of_beq_eq_true same
        exact ⟨_,_,_,setup_iff.mp built,source_iff.mp prepared,Properties.defineProperties_iff.mp applied⟩
  · rintro ⟨h,src,t,built,prepared,applied⟩
    exact Assign.bind_some_iff.mpr ⟨_,setup_iff.mpr built,Assign.bind_some_iff.mpr
      ⟨_,source_iff.mpr prepared,Assign.bind_some_iff.mpr ⟨_,applied.run,rfl⟩⟩⟩

theorem ordered {p out} (ok : Transferred p out) :
    ∃ h src t o mid entries, Installed p.origin.slot (initial p.origin) p.items h ∧
      Source h p.origin.slot p.extension (src,t) ∧ t.node src = some o ∧
      Collects hooks t.nodes.length src t o.ownKeys (.normal entries,mid) ∧
      (entries.map Prod.fst).Sublist o.ownKeys ∧
      Writes target mid entries (.normal (.object target),out) ∧
      out.extra = mid.extra ∧ ∀ j, j ≠ target → out.node j = mid.node j := by
  obtain ⟨h,src,t,setup,prepared,done⟩ := ok
  obtain ⟨o,mid,entries,hit,scan,sub,_,writes⟩ := done.success
  exact ⟨_,_,_,_,_,_,setup,prepared,hit,scan,sub,writes,writes.frame⟩

end JsProof.Test262.DescriptorBag
