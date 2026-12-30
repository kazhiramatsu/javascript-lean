import Test262SmAsyncStringRealm

/-!
Retain every observation in the original order. Exact source and each of its UTF-16 units are compared with a separately parsed string literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncString
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take tight capture literal stringify Definition)
open GeneratorMeta (fn hidden unpack repack)

inductive Sequence : Program → World → World → Prop
  | done : Sequence [] h h
  | next (head : Observed q h) (rest : Sequence qs (q.next h) t) : Sequence (q::qs) h t

def Query.ok (q : Query) := Text.equal q.slice q.expected

theorem sequence_iff {qs : Program} (ready : Ready h) :
    qs.all Query.ok = true ↔ ∃ t, Sequence qs h t := by
  induction qs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done⟩,fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true,Query.ok,Text.equal_iff,
      ←observed_iff ready,ih (ready.after q)]
    constructor
    · rintro ⟨head,t,tail⟩
      exact ⟨t,.next head tail⟩
    · rintro ⟨_,run⟩
      cases run with
      | next h t => exact ⟨h,_,t⟩

theorem Sequence.site (ok : Sequence qs h t) (atSite : q ∈ qs) : ∃ u, Observed q u := by
  induction ok with
  | done => cases atSite
  | next seen _ ih =>
    cases atSite with
    | head => exact ⟨_,seen⟩
    | tail _ rest => exact ih rest

def approved (p : Program) := !p.isEmpty && p.all Query.ok

def Runs (p : Program) := p.isEmpty = false ∧ ∃ t, Sequence p initial t

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.not_eq_true',sequence_iff installed];rfl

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


theorem Pass.unitwise (ok : Pass strict effective) :
    ∃ header body s p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Negative.ascii (bytes body) = true ∧ AsyncSourceText.Scanned false (bytes body) s ∧
    s.render = (bytes body).map Char.toNat ∧ parse s = some p ∧
    ∀ q ∈ p, Captured q ∧ (∃ h, Observed q h) ∧ q.slice.length = q.expected.length ∧
      ∀ n, Text.unitAt q.slice n = Text.unitAt q.expected n := by
  obtain ⟨s,p,⟨header,body,source,comment,scan⟩,read,_,t,run⟩ := ok
  obtain ⟨ascii,seen,lossless⟩ := AsyncSourceText.lex_lossless scan
  refine ⟨header,body,s,p,source,comment,ascii,seen,lossless,read,fun q hit => ?_⟩
  obtain ⟨h,obs⟩ := run.site hit
  exact ⟨sequence.captured read hit,⟨_,obs⟩,obs.units⟩

end JsProof.Test262.SmAsyncString
