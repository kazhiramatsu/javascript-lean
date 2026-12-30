import Test262SmAsyncPropertyRead

/-!
The same heap flows through otherwise separate lexical blocks. Every successful check has a traced value and all block-local names are absent when the last block completes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncProperty
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open GeneratorMeta (World fn unpack repack)
open FunctionNew (deny)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def approved (p : Program) := !p.isEmpty && (run p initial).isSome

def Runs (p : Program) := p.isEmpty = false ∧ ∃ t, Blocks p initial t ∧ t.vars = []

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨nonempty,ok⟩
    cases parsed : run p initial with
    | none => rw [parsed] at ok;cases ok
    | some t =>
      have run := blocks_iff.mp parsed
      exact ⟨nonempty,_,run,run.closed rfl⟩
  · rintro ⟨nonempty,t,run,_⟩
    exact ⟨nonempty,by rw [blocks_iff.mpr run];rfl⟩

theorem Blocks.member (ok : Blocks p s t) (found : b ∈ p) :
    ∃ h u, Steps b h u := by
  induction ok with
  | nil => cases found
  | next head _ ih =>
    cases found with
    | head => exact ⟨_,_,head⟩
    | tail _ rest => exact ih rest

theorem Runs.verified (ok : Runs p) (blockAt : b ∈ p) (site : Cmd.check e a ∈ b) :
    ∃ h, ValueOf h e a.value := by
  obtain ⟨_,_,trace,_⟩ := ok
  obtain ⟨_,_,steps⟩ := trace.member blockAt
  exact steps.test site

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

end JsProof.Test262.SmAsyncProperty
