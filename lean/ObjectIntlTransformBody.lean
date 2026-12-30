import ObjectIntlTransformRead

/-!
Reconstruction and inclusion in the separated-field necessary grammar.
A parsed transformation has a source language, one or more fields, or both.
Duplicate field names are withheld at this stage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts Keyword guarded)
open LanguageId (Entry)
open LocaleOptions (Variants)

theorem prefixValid {p : Text → Bool} {q : Parts → Prop} {xs : Parts} {x : Option Text}
    (ok : x.all p = true) (rest : q xs) : Optional p q (x.toList ++ xs) := by
  cases x with
  | none => exact .absent rest
  | some x => exact .present ok rest

theorem variantsValid {xs seen ys} (valid : Variants seen xs) (more : Tail .separated ys) :
    Tail .separated (xs ++ ys) := by
  induction valid with
  | endOf => exact more
  | next fit _ _ ih => exact .variant fit ih

theorem Root.valid {x : Entry} {ys : Parts} (ok : Root x) (more : Tail .separated ys) :
    Necessary .separated (leading (some x) ++ ys) := by
  change Necessary .separated (x.language::(x.subtags ++ ys))
  rw [Entry.subtags,List.append_assoc,List.append_assoc]
  exact .language ok.language (prefixValid ok.script
    (prefixValid ok.region (variantsValid ok.variants more)))

structure Body where
  root : Option Entry
  fields : List Keyword

def parse (xs : Parts) : Option Body := do
  guard (xs ≠ [])
  let (name,rest) := extract xs
  guard (allowed name)
  let data ← fields rest.length rest
  return ⟨name,data⟩

structure Parsed (xs : Parts) (b : Body) : Prop where
  component : ∀ r, b.root = some r → Root r
  field : Fields (extract xs).2 b.fields
  words : leading b.root ++ b.fields.flatMap Keyword.words = xs
  legal : Necessary .separated xs

theorem parsed {xs b} (ok : parse xs = some b) : Parsed xs b := by
  obtain ⟨nonempty,body⟩ := guarded ok
  obtain ⟨valid,more⟩ := guarded body
  obtain ⟨ks,hit,eq⟩ := Assign.bind_some_iff.mp more
  cases eq
  have checked : Fields (extract xs).2 ks := fields_ok hit
  have all := extracted xs
  refine ⟨fun _ present => root present valid,checked,?_,?_⟩
  · change leading (extract xs).1 ++ ks.flatMap Keyword.words = xs
    rw [checked.join,all]
  · cases chosen : (extract xs).1 with
    | none =>
      rw [chosen] at all
      change (extract xs).2 = xs at all
      rcases checked.first with nil|field
      · exact False.elim (nonempty (all.symm.trans nil))
      · exact all ▸ Necessary.fields field
    | some r =>
      rw [chosen] at all
      have start := root chosen valid
      have rest : Tail .separated (extract xs).2 := by
        rcases checked.first with nil|initial
        · rw [nil];exact .stop
        · exact .fields initial
      exact all ▸ start.valid rest

theorem permitted {xs b} (hit : parse xs = some b) : plausible .separated xs = true :=
  (parsed hit).legal.checked

end JsProof.Objects.Intl.Transform
