import FlowClassStringPairRead

/-! The default primitive conversion is required only for the loose
    comparison. The strict and already-string paths cannot call it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPair.PairFlow
open Objects (Key)
open Flow.Linear (effect sequence machine fetch insist isolate)
open Flow.Linear.Query (Reads)
open StringScripts (World State)
open StringScripts.StringFlow (Code V fire fires)
open GeneratorMeta (key num)
open StringCreation.CreationFlow (call call_iff kind kind_reads verify verify_effect)

open Flow.Linear.Commands (receipt)

def comparePair (a b : V) : Comparison → Code Unit
  | .strict yes =>
    if GeneratorMeta.strict a b = yes then .done () else .blocked "strict equality"
  | .loose =>
    match a,b with
    | .primitive (.text s),.object i => verify (.object i) (.compareText false true s)
    | _,_ => .blocked "expected a string and a wrapper"
  | .differentStrings =>
    match a,b with
    | .primitive (.text x),.primitive (.text y) =>
      if x = y then .blocked "expected different type names" else .done ()
    | _,_ => .blocked "expected type names"

theorem compared_effect (a b op h) :
    effect (comparePair a b op) h = (compareValues h a b op).map receipt := by
  cases op with
  | strict yes =>
    rw [comparePair,compareValues]
    split <;> rfl
  | loose =>
    rcases a with (d|_|_) <;> try rfl
    cases d <;> try rfl
    cases b <;> try rfl
    rw [comparePair,compareValues,verify_effect]
  | differentStrings =>
    rcases a with (d|_|_) <;> try rfl
    rcases b with (e|_|_) <;> try solve | cases d <;> rfl
    cases d <;> try rfl
    cases e <;> try rfl
    rw [comparePair,compareValues]
    split <;> rfl

theorem compared {a b op h t} :
    Flow.Runs machine (comparePair a b op) h () t ↔ Compared h a b op t := by
  rw [Flow.Linear.runs_iff,compared_effect,← compare_iff]
  cases compareValues h a b op
  · exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  · exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem loose {s i h t} :
    Flow.Runs machine (comparePair (.primitive (.text s)) (.object i) .loose) h () t ↔
      Converts h i s t := compared.trans (compare_iff.symm.trans loose_iff)

theorem strict {s i h t} :
    Flow.Runs machine (comparePair (.primitive (.text s)) (.object i) (.strict false)) h () t ↔
      t = h := by
  rw [compared,← compare_iff,strict_distinct]
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => by rw [eq]⟩

end JsProof.Test262.StringPair.PairFlow
