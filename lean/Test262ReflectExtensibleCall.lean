import Test262ReflectExtensibleRealm

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectExtensible
open Objects
open DescriptorScripts (State Store V)

def agrees : Claim → Objects.Completion V → Bool
  | .discard,.normal _ => true
  | .returned b,.normal (.primitive (.flag answer)) => b == answer
  | .typeError,.typeError => true
  | _,_ => false

def prevent (w : World) (x : String) (claim : Claim) : Option World := do
  let i ← resolve w x
  let (result,t) ← Reflection.run (ops w.links) w.heap .prevent (.object i) []
  guard (!t.extra.invalid && agrees claim result)
  return {w with heap := t}

def Prevented (w : World) (x : String) (claim : Claim) (v : World) : Prop :=
  ∃ i tag t, resolve w x = some i ∧
    Reflection.Executes (ops w.links) w.heap .prevent (.object i) [] (tag,t) ∧
    (!t.extra.invalid && agrees claim tag) = true ∧ v = {w with heap := t}

theorem prevented_iff {w v : World} {x : String} {c : Claim} :
    prevent w x c = some v ↔ Prevented w x c v := by
  constructor
  · intro ok
    obtain ⟨i,init,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,t⟩,called,next⟩ := Assign.bind_some_iff.mp more
    obtain ⟨checked,done⟩ := DescriptorScripts.guard_then.mp next
    cases done
    exact ⟨i,tag,t,init,Reflection.run_iff.mp called,checked,rfl⟩
  · rintro ⟨i,tag,t,init,called,checked,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨i,init,Assign.bind_some_iff.mpr
      ⟨_,Reflection.run_iff.mpr called,DescriptorScripts.guard_then.mpr ⟨checked,rfl⟩⟩⟩

def defineFails (w : World) (x : String) (k : Values.Text) : Option World := do
  let i ← plain w x
  let obj ← w.heap.node i
  guard (Objects.Properties.define obj (.string k) {}).isNone
  return w

theorem denied {w v : World} {x : String} {k : Values.Text}
    (ok : defineFails w x k = some v) :
    ∃ i obj, plain w x = some i ∧ w.heap.node i = some obj ∧
      (¬ ∃ next, Objects.Properties.Applied obj (.string k) {} next) ∧ v = w := by
  obtain ⟨i,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨blocked,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  refine ⟨i,o,found,node,?_,rfl⟩
  rintro ⟨next,valid⟩
  rw [Objects.Properties.define_iff.mpr valid] at blocked
  cases blocked

def changeFails (w : World) (x : String) : Option World := do
  let i ← plain w x
  let (.typeError,t) ← Prototypes.Change.run DescriptorScripts.root .object w.heap
    (.object i) (.object 1) | none
  return {w with heap := t}

theorem cannot_change {w v : World} {x : String} (ok : changeFails w x = some v) :
    ∃ i, plain w x = some i ∧ Prototypes.Change.Applied DescriptorScripts.root .object w.heap
      (.object i) (.object 1) (.typeError,v.heap) ∧ v.links = w.links := by
  obtain ⟨i,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,t⟩,run,done⟩ := Assign.bind_some_iff.mp more
  cases tag with
  | typeError => cases done; exact ⟨i,found,Prototypes.Change.applied run,rfl⟩
  | _ => cases done

end JsProof.Test262.ReflectExtensible
