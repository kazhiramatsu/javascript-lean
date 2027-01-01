import FlowClassApplyArray

/-! Compile a single descriptor definition. After key conversion,
    validation uses the live heap. An ordinary definition applies directly,
    while an exotic receiver rechecks accessibility after conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Descriptors.ApplyFlow
open Objects DescriptorScripts
open Objects.Properties (Fields Method)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next)

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun f self args => emit (hooks.call f self args)

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire hooks.call := by
  intro id recv args h out t
  rw [Flow.Linear.runs_iff]; rfl

def commit (m : Method) (i : ObjectId) (k : Key) (d : Fields) : Reply V :=
  .read fun h => insist (accessible h i k) <|
  if !h.extra.arrays.contains i then Flow.DescriptorEffect.apply m i k d
  else next (indexed i k d) (fun ok => .done (m.result i ok))

theorem commit_effect (m i k d h) :
    effect (commit m i k d) h = applyFields m h i k d := by
  rw [commit,effect,applyFields]
  cases access : accessible h i k with
  | false => rfl
  | true =>
    change effect (if !h.extra.arrays.contains i then Flow.DescriptorEffect.apply m i k d
      else next (indexed i k d) (fun ok => .done (m.result i ok))) h =
        (if !h.extra.arrays.contains i then Objects.Properties.applyOne m h i k d
         else do
           let out ← defineArray h i k d
           out.bind fun b t => some (m.result i b,t))
    cases h.extra.arrays.contains i with
    | false => exact effect_of_implements (Flow.DescriptorEffect.apply_iff m i k d) h
    | true =>
      rw [ite_eq_right (by exact fun h => nomatch h),ite_eq_right (by exact fun h => nomatch h)]
      rw [next,sequence,indexed_effect]
      cases defineArray h i k d with
      | none => rfl
      | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

def define (reflect : Bool) (target key attrs : V) : Reply V :=
  match target with
  | .object i =>
    let m := if reflect then Method.reflect else Method.object
    .read fun h => fetch (propertyKey h key) fun k =>
    if ordinary h i then
      Flow.DescriptorEffect.define m hooks fire h.nodes.length target k attrs
    else next (Flow.DescriptorEffect.descriptor hooks fire h.nodes.length attrs) (commit m i k)
  | _ => .done .typeError

theorem define_effect (reflect target key attrs h) :
    effect (define reflect target key attrs) h = defineSingle h reflect target key attrs := by
  cases target with
  | object i =>
    rw [define,effect,defineSingle]
    apply Reads.visit
    intro k
    cases ord : ordinary h i with
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact effect_of_implements (Flow.DescriptorEffect.define_iff dispatch _ _ _ _ _) h
    | false =>
      rw [ite_eq_right (by exact fun h => nomatch h),next,sequence,
        effect_of_implements (Flow.DescriptorEffect.descriptor_iff dispatch _ _)]
      cases Objects.Properties.toDescriptor hooks h h.nodes.length attrs with
      | none => rfl
      | some r =>
        rcases r with ⟨out,t⟩
        cases out with
        | normal d => exact commit_effect ..
        | _ => rfl
  | _ => rfl

end JsProof.Test262.Descriptors.ApplyFlow
