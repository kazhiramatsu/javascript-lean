import Test262EnumerateValuesRecordBuild

/-! Require successful writes. The proxy receiver is passed all the
way through OrdinarySetWithOwnDescriptor. Getter identities come from
the evaluated property bag and ToPropertyDescriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateValuesRecord
open Objects Values DescriptorScripts

def write (proxy : Bool) (h : Store) (k : Key) (v : V) :=
  let i := receiverId proxy
  Proxies.set base DescriptorScripts.invoke h i k v (.object i)

def step (proxy : Bool) (h : Store) : Change → Option Store
  | .write k s => do
    let v ← scalarValue s
    let (.normal true,t) ← write proxy h k v | none
    return t
  | .define k expr => do
    let (v,s) ← checkValue h expr
    let (.normal d,u) ← Objects.Properties.toDescriptor hooks s s.nodes.length v | none
    let (.normal true,t) ← define proxy u k d | none
    return t

inductive Updated (proxy : Bool) (h : Store) : Change → Store → Prop where
  | write : scalarValue s = some v →
      EnumerateValuesRecord.write proxy h k v = some (.normal true,t) →
      Updated proxy h (.write k s) t
  | change : checkValue h expr = some (v,s) →
      Objects.Properties.toDescriptor hooks s s.nodes.length v = some (.normal d,u) →
      define proxy u k d = some (.normal true,t) →
      (proxy = false ∧ ready = u ∨ proxy = true ∧ probe u 2 .define = some (.normal .undef,ready)) →
      Proxies.Redefined.Applied ready 1 k d t → Updated proxy h (.define k expr) t

theorem updated {proxy h c t} (ok : step proxy h c = some t) : Updated proxy h c t := by
  cases c with
  | write =>
    unfold step at ok
    obtain ⟨v,scalar,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨out,s⟩,ran,endOk⟩ := Assign.bind_some_iff.mp next
    cases out with
    | normal b =>
      cases b
      · cases endOk
      cases endOk
      exact .write scalar ran
    | _ => cases endOk
  | define =>
    unfold step at ok
    obtain ⟨⟨v,s⟩,descriptor,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨fields,u⟩,converted,next⟩ := Assign.bind_some_iff.mp next
    cases fields with
    | normal d =>
      obtain ⟨⟨out,w⟩,ran,endOk⟩ := Assign.bind_some_iff.mp next
      cases out with
      | normal b =>
        cases b
        · cases endOk
        cases endOk
        obtain ⟨before,probeOk,applied⟩ := forwarded ran
        exact .change descriptor converted ran probeOk applied
      | _ => cases endOk
    | _ => cases next

def applyAll (proxy : Bool) : Store → List Change → Option Store
  | h,[] => some h
  | h,c::cs => do applyAll proxy (← step proxy h c) cs

inductive Changes (proxy : Bool) : Store → List Change → Store → Prop where
  | done : Changes proxy h [] h
  | more : Updated proxy h c t → Changes proxy t cs u → Changes proxy h (c::cs) u

theorem changed {proxy h cs u} (ok : applyAll proxy h cs = some u) : Changes proxy h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [applyAll] at ok
    obtain ⟨mid,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .more (updated first) (ih last)

end JsProof.Test262.EnumerateValuesRecord
