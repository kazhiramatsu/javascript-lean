import Test262ReflectDataCall
import ObjectEnumerateOrdinary

/-! Descriptor-only enumeration retains all own strings in order.
The result array is used only to compare its dense elements. The
wrapper in the primitive hasOwnProperty branch is temporary. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open Objects
open DescriptorScripts (Store State V)
open Values (Text)

def expected (h : Store) (v : V) (e : DataTerm) : Option Store := do
  let (want,t) ← DescriptorScripts.checkValue h e
  guard (Test262.Properties.same v want)
  return t

def observe (use : Use) (pair : V × Store) : Option Store := do
  let (v,t) := pair
  match use with
  | .discard => return t
  | .declare x | .assign x =>
    let _ ← DescriptorScripts.lookup t x
    return DescriptorScripts.bindName t x v
  | .compare e => expected t v e

theorem comparison {v : V} {h t : Store} {e : DataTerm}
    (ok : observe (.compare e) (v,h) = some t) :
    ∃ want, DescriptorScripts.eval h e = some (.normal want,t) ∧
      Test262.Properties.same v want = true := by
  obtain ⟨⟨want,s⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp rest
  cases eq
  obtain ⟨⟨tag,u⟩,read,result⟩ := Assign.bind_some_iff.mp seen
  cases tag with
  | normal => cases result;exact ⟨want,read,same⟩
  | _ => cases result

def own (h : Store) (base key e : DataTerm) : Option Store := do
  let (v,s) ← DescriptorScripts.checkValue h base
  let (name,t) ← DescriptorScripts.checkValue s key
  let k ← DescriptorScripts.propertyKey t name
  let o ← match v with
    | .object i => do
      guard (ordinary t i && DescriptorScripts.extendsRoot t i t.nodes.length)
      t.node i
    | input => Assign.wrapper (fun _ => some DescriptorScripts.root) input
  expected t (.primitive (.flag (o.own k).isSome)) e

def freeze (h : Store) (x : String) : Option Store := do
  let .object i ← DescriptorScripts.lookup h x | none
  guard (ordinary h i)
  let (.normal true,t) ← Integrity.run Integrity.ordinary h i (.set .frozen) | none
  return t

def factory : Arrays.Factory State :=
  ⟨some DescriptorScripts.root,fun i s => {s with arrays := i :: s.arrays}⟩

def strings (o : Object) := o.ownKeys.filterMap Enumerate.onlyNames

def keys (h : Store) (x : String) (want : List Text) : Option Store := do
  let .object i ← DescriptorScripts.lookup h x | none
  guard (ordinary h i)
  let o ← h.node i
  let (_,t) ← Enumerate.create factory h (strings o)
  guard (decide (strings o = want.map (fun units => Objects.Value.primitive (.text units))))
  return t

def enumerate := Enumerate.ordinary factory DescriptorScripts.invoke (fun _ _ => none)

theorem enumerated {h t : Store} {x : String} {want : List Text}
    (ok : keys h x want = some t) :
    ∃ i o j trace, DescriptorScripts.lookup h x = some (.object i) ∧ h.node i = some o ∧
      strings o = want.map (fun units => Objects.Value.primitive (.text units)) ∧
      Enumerate.Enumerates enumerate h .names (.object i)
        ⟨.normal j,t,trace ++ [.array (strings o) j]⟩ := by
  obtain ⟨v,lookup,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object i =>
    obtain ⟨_,checked⟩ := DescriptorScripts.guard_then.mp rest
    obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp checked
    obtain ⟨⟨j,u⟩,created,test⟩ := Assign.bind_some_iff.mp more
    obtain ⟨matching,eq⟩ := DescriptorScripts.guard_then.mp test
    cases eq
    refine ⟨i,o,j,[.effect (.keys i (.normal o.ownKeys))],lookup,node,
      of_decide_eq_true matching,Enumerate.run_iff.mp ?_⟩
    unfold enumerate
    rw [Enumerate.names node,Enumerate.observed]
    change (Enumerate.create factory h (strings o)).map _ = _
    rw [created]
    rfl
  | _ => cases rest

end JsProof.Test262.ReflectData
