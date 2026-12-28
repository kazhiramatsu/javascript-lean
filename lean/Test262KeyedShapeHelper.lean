import Test262KeyedShapeRealm

/-!
Use the pinned property-helper semantics. A readonly species property
is tested by reading its getter, attempting an ordinary write and then
reading back with the constructor as receiver. Configurability is probed
by actually deleting the property without restoring it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)
open ObjectBox (World)

def graph := ClassBoxed.graph

def verify (h : World) (id : ObjectId) (k : Key) (q : Probe) : Option Unit := do
  let (_,_) ← q.run (graph h) id k
  return ()

def Verified (h : World) (id : ObjectId) (k : Key) (q : Probe) :=
  ∃ d t, GeneratorMeta.Probed (graph h) id k q d t

theorem verified {h : World} {id : ObjectId} {k : Key} {q : Probe}
    (ok : verify h id k q = some ()) : Verified h id k q := by
  obtain ⟨⟨_,_⟩,hit,_⟩ := unpack ok
  exact ⟨_,_,GeneratorMeta.probed hit⟩

def initialValue (s : Site) := Value.object s.owner
def trial := str "unlikelyValue"

def read (h : World) (s : Site) : Option Unit := do
  let (.normal v,_) ← Objects.get speciesCall h s.owner s.key (initialValue s) 1 | none
  guard (decide (v = initialValue s))

def Read (h : World) (s : Site) :=
  Get speciesCall h s.owner s.key (initialValue s) 1 (.normal (initialValue s),h)

def readonly (h : World) (s : Site) : Option World := do
  guard (decide (s.slot = .species))
  read h s
  let (.normal false,t) ← Objects.set speciesCall h s.owner s.key trial (initialValue s) 1 | none
  read t s
  return t

def Readonly (h : World) (s : Site) (t : World) :=
  s.slot = .species ∧ Read h s ∧
    Objects.Set speciesCall h s.owner s.key trial (initialValue s) 1 (.normal false,t) ∧
    Read t s ∧ initialValue s ≠ trial

def visibility (h : World) (s : Site) : Option Unit := do
  let o ← h.node s.owner
  guard (decide (o.own s.key = some s.d))
  let _ ← GeneratorMeta.deleteCheck (graph h).heap s.owner s.key true
  return ()

def VisibleChecks (h : World) (s : Site) :=
  (∃ o, h.node s.owner = some o ∧ o.own s.key = some s.d) ∧
    ¬ JsProof.Test262.Properties.Enumerates h s.owner s.key ∧
    ∃ z, GeneratorMeta.TestedDelete (graph h).heap s.owner s.key true z

variable {h t : World} {s : Site}

theorem species_stateless {v : V} {d : Option Descriptor}
    {out : Outcome ObjectBox.State V}
    (result : Objects.Read speciesCall h v d out) : out.2 = h := by
  cases result with
  | getter =>
    unfold speciesCall
    split <;> rfl
  | _ => rfl

theorem read_sound (ok : read h s = some ()) : Read h s := by
  obtain ⟨⟨out,t⟩,got,rest⟩ := unpack ok
  cases out with
  | normal v =>
    cases of_decide_eq_true (guarded rest)
    have actual := get_iff.mpr got
    obtain ⟨_,_,result⟩ := actual
    have eq : t = h := species_stateless result
    cases eq
    exact get_iff.mpr got
  | _ => cases rest

theorem checked (ok : readonly h s = some t) : Readonly h s t := by
  obtain ⟨_,slot,rest⟩ := unpack ok
  obtain ⟨⟨⟩,old,rest⟩ := unpack rest
  obtain ⟨⟨r,_⟩,set,rest⟩ := unpack rest
  cases r with
  | normal b =>
    cases b <;> try cases rest
    obtain ⟨⟨⟩,now,done⟩ := unpack rest
    cases done
    exact ⟨of_decide_eq_true (guarded slot),read_sound old,set_iff.mpr set,
      read_sound now,fun bad => by cases bad⟩
  | _ => cases rest

theorem hidden {o : Object} (node : h.node s.owner = some o) (hit : o.own s.key = some s.d) :
    ¬ JsProof.Test262.Properties.Enumerates h s.owner s.key := by
  intro path
  generalize eq : s.key = k at hit path
  cases path with
  | own found slot visible =>
    cases Option.some.inj (node.symm.trans found)
    cases Option.some.inj (hit.symm.trans slot)
    cases visible
  | parent found absent _ _ =>
    cases Option.some.inj (node.symm.trans found)
    cases (hit.symm.trans absent)

theorem visibleChecks (ok : visibility h s = some ()) : VisibleChecks h s := by
  obtain ⟨_,node,rest⟩ := unpack ok
  obtain ⟨_,own,rest⟩ := unpack rest
  obtain ⟨_,checked,_⟩ := unpack rest
  have hit := of_decide_eq_true (guarded own)
  exact ⟨⟨_,node,hit⟩,hidden node hit,_,GeneratorMeta.deleteChecked checked⟩
end JsProof.Test262.KeyedShape
