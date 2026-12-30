import Test262HarnessProbeRead

/-!
Proof for the legacy descriptor helper self-tests. Each call requires an
own property and the operation associated with the requested flag. A
catch cannot pass when the corresponding operation returns normally.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessProbe
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)

def lex := HarnessSelf.lex

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,sound ok strict⟩

theorem caught_needs_throw {strict s out}
    (ok : Observed strict s .caught out) :
    out ≠ .returned ∧ ∃ u, Caught strict [] u := by
  cases out with
  | returned => cases ok
  | _ => exact ⟨(by intro h; cases h),ok⟩

theorem length_grows_first {s : Frame} {n}
    (branded : s.h.extra.arrays.contains s.id = true)
    (length : s.name = Assign.lengthKey) (bounded : Arrays.asLength n = some 3) :
    DescriptorScripts.selectTrial s.h s.id s.name (.primitive (.number n)) =
      some (.primitive (.number (.ofNat 4))) := by
  unfold DescriptorScripts.selectTrial
  rw [branded,length]
  change (do
    let k ← Arrays.asLength n
    return Objects.Value.primitive (.number (.ofNat (k+1)))) = _
  rw [bounded]
  rfl

end JsProof.Test262.HarnessProbe
