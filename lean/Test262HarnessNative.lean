import Test262HarnessNativeEffects

/-!
Success is the conjunction of normal termination of both dense visits. Failed negative probes would escape through the diagnostic and are not a witness of successful catching.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessNative
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def admitted (xs : List Text) := !xs.isEmpty && xs.all (fun s => s.all (fun u => decide (u < 128)))

def approved (p : Program) :=
  admitted p.successes && admitted p.failures &&
  classified true p.successes && classified false p.failures

def Runs (p : Program) :=
  admitted p.successes = true ∧ admitted p.failures = true ∧
  ∃ m t, Visits true p.successes HarnessSelf.initial m ∧ Visits false p.failures m t

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨first,second⟩,yes⟩,no⟩
    obtain ⟨m,good⟩ := (classified_iff (h:=HarnessSelf.initial)).mp yes
    obtain ⟨t,bad⟩ := (classified_iff (h:=m)).mp no
    exact ⟨first,second,m,t,good,bad⟩
  · rintro ⟨first,second,m,t,yes,no⟩
    exact ⟨⟨⟨first,second⟩,(classified_iff (h:=HarnessSelf.initial)).mpr ⟨m,yes⟩⟩,
      (classified_iff (h:=m)).mpr ⟨t,no⟩⟩

theorem Runs.total (ok : Runs p) :
    ∃ t, Visits true p.successes HarnessSelf.initial HarnessSelf.initial ∧
      Visits false p.failures HarnessSelf.initial t ∧
      t.nodes.length = HarnessSelf.initial.nodes.length + p.failures.length ∧
      t.extra = HarnessSelf.initial.extra := by
  obtain ⟨_,_,m,t,yes,no⟩ := ok
  cases yes.unchanged
  exact ⟨t,yes,no,no.count⟩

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

end JsProof.Test262.HarnessNative
