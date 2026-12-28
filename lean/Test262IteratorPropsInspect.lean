import Test262IteratorPropsRealm

/-!
getOwnPropertyDescriptor allocates an ordinary descriptor record,
so get and set hold function identities and the absent value and
writable fields use the actual prototype lookup. The property helper
also tests writing, restoring and deleting its target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

def graph (h : Memory) : GeneratorMeta.World :=
  {helpers := .property,heap := ⟨h.nodes,()⟩}

def verify (h : Memory) (i : ObjectId) (k : Key) (q : Probe) : Option Unit := do
  let _ ← q.run (graph h) i k
  return ()

theorem verified {h i k q} (ok : verify h i k q = some ()) :
    ∃ d t, GeneratorMeta.Probed (graph h) i k q d t := by
  obtain ⟨⟨d,t⟩,hit,_⟩ := unpack ok
  exact ⟨d,t,GeneratorMeta.probed hit⟩

def fromFn (q : Probe) : Option Unit := do
  let h := realm false
  guard (decide (staticRead h iterCtor (key "from") = some (.object fromId)))
  verify h iterCtor (key "from") q

def metadata (draft : Bool) (field : Option Text) (q : Probe) : Option Unit := do
  let h ← discover draft
  let _ ← findMethod draft h iterProto
  match field with
  | none => verify h iterProto (methodKey draft) q
  | some name => verify h (method draft) (.string name) q

def TypeOf (i : ObjectId) (draft : Bool) :=
  i = IteratorStream.identityFn ∨ (draft = true ∧ i = disposeFn)

def callable (draft : Bool) (expected : Text) : Option Unit := do
  let h ← discover draft
  let _ ← findMethod draft h iterProto
  let _ ← h.node (method draft)
  guard (decide (expected = ascii "function"))

theorem function_type {draft expected} (ok : callable draft expected = some ()) :
    ∃ h o, discover draft = some h ∧ h.node (method draft) = some o ∧
      TypeOf (method draft) draft ∧ expected = ascii "function" ∧
      ∀ ops, Get ops h iterProto (methodKey draft) (.object iterProto)
        h.nodes.length (.normal (.object (method draft)),h) := by
  obtain ⟨h,disc,rest⟩ := unpack ok
  obtain ⟨⟨⟩,found,rest⟩ := unpack rest
  obtain ⟨o,node,rest⟩ := unpack rest
  refine ⟨h,o,disc,node,?_,of_decide_eq_true (guarded rest),method_found found⟩
  cases draft with
  | false => exact .inl rfl
  | true => exact .inr ⟨rfl,rfl⟩

def record (h : Memory) (s : Site) : Option (ObjectId × Memory) := do
  let p ← IteratorShape.readPrototype h iterCtor
  guard (decide (p = iterProto))
  let (.normal (.object i),t) ← IntrinsicOwn.getOwnDescriptor h p root s.key | none
  return (i,t)

theorem recorded {h s i t} (ok : record h s = some (i,t)) :
    (∀ ops, Get ops h iterCtor (key "prototype") (.object iterCtor) h.nodes.length
        (.normal (.object iterProto),h)) ∧
    IntrinsicOwn.getOwnDescriptor h iterProto root s.key = some (.normal (.object i),t) := by
  obtain ⟨p,look,rest⟩ := unpack ok
  obtain ⟨_,yes,rest⟩ := unpack rest
  have eq : p = iterProto := of_decide_eq_true (guarded yes)
  cases eq
  obtain ⟨⟨exit,u⟩,hit,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | object j =>
      cases rest
      exact ⟨IteratorShape.readPrototype_ok look,hit⟩
    | _ => cases rest
  | _ => cases rest

def project (s : Site) (typeOf : Bool) (v : V) : Option V := do
  if !typeOf then return v
  match v with
  | .object i =>
    guard (decide (i = s.getter ∨ i = s.setter))
    return str "function"
  | .primitive .undef => return str "undefined"
  | .primitive (.flag _) => return str "boolean"
  | _ => none

def dataRead (h : Memory) (i : ObjectId) (k : Key) : Option V := do
  let hit ← search h i k h.nodes.length
  match hit with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

theorem data_read {h i k v} (ok : dataRead h i k = some v) (ops : Calls Cell) :
    Get ops h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨hit,found,rest⟩ := unpack ok
  cases hit with
  | none =>
    cases rest
    exact ⟨_,search_iff.mpr found,.absent⟩
  | some info =>
    obtain ⟨owner,d⟩ := info
    cases d with
    | data =>
      cases rest
      exact ⟨_,search_iff.mpr found,.data⟩
    | _ => cases rest

def check (h : Memory) (i : ObjectId) (s : Site) (a : Inspection) : Option Unit := do
  let v ← dataRead h i a.part.key
  let value ← project s a.typeOf v
  guard (decide (value = .primitive a.expected))

theorem checked {h i s a} (ok : check h i s a = some ()) :
    ∃ v, (∀ ops, Get ops h i a.part.key (.object i) h.nodes.length
      (.normal v,h)) ∧ project s a.typeOf v = some (.primitive a.expected) := by
  obtain ⟨v,hit,rest⟩ := unpack ok
  obtain ⟨value,got,rest⟩ := unpack rest
  have same : value = .primitive a.expected := of_decide_eq_true (guarded rest)
  exact ⟨v,data_read hit,same ▸ got⟩

def inspect (s : Site) (claims : List Inspection) : Option Unit := do
  let (i,h) ← record (realm false) s
  guard (claims.all fun a => (check h i s a).isSome)

theorem inspected {s checks} (ok : inspect s checks = some ()) :
    ∃ i t, IntrinsicOwn.getOwnDescriptor (realm false) iterProto root s.key =
      some (.normal (.object i),t) ∧ ∀ a ∈ checks, check t i s a = some () := by
  obtain ⟨⟨i,t⟩,got,rest⟩ := unpack ok
  refine ⟨i,t,(recorded got).2,?_⟩
  have all := guarded rest
  clear rest ok
  intro a mem
  induction checks with
  | nil => cases mem
  | cons b cs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp all
    cases mem with
    | head =>
      change (check t i s a).isSome = true at one
      cases seen : check t i s a with
      | none => rw [seen] at one;cases one
      | some u => cases u;rfl
    | tail _ later => exact ih more later
end JsProof.Test262.IteratorProps
