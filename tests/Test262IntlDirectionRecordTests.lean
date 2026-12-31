import ObjectIntlInfoRecords

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Intl.Info.RecordTests

example (p : ObjectId) (direction : Option Bool) :
    (textObject p direction).ownKeys = [Options.field "direction"] := rfl

example (p : ObjectId) : (textObject p none).own (Options.field "direction") =
    some (.data .undef true true true) := (text_result (⟨[],()⟩ : Heap Unit) p none).field

example (p : ObjectId) : (textObject p none).own (Options.field "direction") ≠ none := by
  rw [(text_result (⟨[],()⟩ : Heap Unit) p none).field]
  intro bad; contradiction

example (p : ObjectId) : (textObject p (some false)).own (Options.field "direction") =
    some (.fresh (Locales.text (Options.ascii "ltr"))) :=
  (text_result (⟨[],()⟩ : Heap Unit) p (some false)).field

example {S} (h : Heap S) (p : ObjectId) (call : Calls S) :
    let t := (h.allocate (textObject p none)).2
    Get call t h.nodes.length (Options.field "direction") (.object h.nodes.length) 1
      (.normal .undef,t) := (text_result h p none).observed call

end JsProof.Objects.Intl.Info.RecordTests

#print axioms JsProof.Objects.Intl.Info.TextResult.observed
#print axioms JsProof.Objects.Intl.Info.text_known
