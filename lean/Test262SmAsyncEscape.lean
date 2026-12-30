import Test262SmAsyncEscapeTail

/-!
Authenticate the whole script and prove the helper pairs, both await-binding rejections and the final call versus arrow execution in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def approved (p : Program) :=
  !p.examples.isEmpty && p.examples.all checkPair &&
  decide (parseText p.keywordAwait = some (.reserved false)) &&
  decide (parseText p.escapedAwait = some (.reserved true)) && p.values.approved

def Finish (p : Program) (strict : Bool) :=
  ∃ h, Series strict p.examples initial h ∧
    Rejection strict p.keywordAwait h ∧
    Rejection strict p.escapedAwait (SmCaught.next h) ∧
    ∃ a b c d t, Tail strict p.values (SmCaught.next (SmCaught.next h)) a b c d t

structure Runs (p : Program) : Prop where
  nonempty : p.examples.isEmpty = false
  plain : Parsed p.keywordAwait (.reserved false)
  escaped : Parsed p.escapedAwait (.reserved true)
  checks : p.values.approved = true
  completes : ∀ strict, Finish p strict

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_true_eq,parsed_iff,parsed_iff]
  constructor
  · rintro ⟨⟨⟨⟨nonempty,all⟩,word⟩,escaped⟩,values⟩
    refine ⟨nonempty,word,escaped,values,fun strict => ?_⟩
    obtain ⟨h,series⟩ := (series_iff initialized.2.1 strict).mp all
    have ok : SmCaught.Ready h := series.retains initialized.2.1
    have base : Has h {} := series.retains initialized.1
    have still : Has (SmCaught.next (SmCaught.next h)) {} :=
      Heap.allocate_preserves (Heap.allocate_preserves base _) _
    exact ⟨h,series,rejected ok strict word .awaitBinding,rejected ok.after strict escaped
      .awaitBinding,executes still values strict⟩
  · intro ok
    obtain ⟨h,run,_⟩ := ok.completes true
    exact ⟨⟨⟨⟨ok.nonempty,(series_iff initialized.2.1 true).mpr ⟨h,run⟩⟩,
      ok.plain⟩,ok.escaped⟩,ok.checks⟩

theorem Series.visited (ok : Series strict xs h t) (whereAt : s ∈ xs) :
    ∃ i j, Pair strict s i j := by
  induction ok with
  | done => cases whereAt
  | next head _ ih =>
    cases whereAt with
    | head => exact ⟨_,_,head⟩
    | tail _ more => exact ih more

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmAsyncEscape
