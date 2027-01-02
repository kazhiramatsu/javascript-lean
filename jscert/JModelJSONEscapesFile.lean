import JModelJSONStringifyFile
import Test262JSONStringEscapes

/-!
String and property escapes are measured in the complete emitted
text. Each count uses the concrete default-limit split and includes
empty fields, with the original checks on array and string sizes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONEscapesFile
open Test262 JSONStringEscapes
open Values (Text)
open Objects.Strings

def Output (p : JSONStringEscapes.Program) (text : Text) :=
  ∃ h t, JSONEscapeDictionary.Dictionary p.entries h ∧ text.length ≤ 9007199254740991 ∧
    JSONEffect.Emit (JSONStringifyFile.call (args p)) h (.normal (some text),t)

theorem output {p text} : Output p text ↔ Produced p text :=
  exists_congr fun _ => exists_congr fun _ => and_congr .rfl (and_congr .rfl JSONStringifyFile.called)

def Count (text : Text) (n : Nat) (entry : Text × Text) :=
  let fields := Splitting.split text (some entry.2) (Splitting.limit none)
  entry.2 ≠ [] ∧ fields.length = n+1 ∧ fields.length ≤ 4294967295 ∧ fields.length - 1 = n

theorem count {text n entry} : Count text n entry ↔ Counted text n entry := by
  constructor
  · rintro ⟨nonempty,len,bound,eq⟩
    exact ⟨nonempty,_,Splitting.split_iff.mp rfl,len,bound,eq⟩
  · rintro ⟨nonempty,fields,split,len,bound,eq⟩
    cases Splitting.split_iff.mpr split
    exact ⟨nonempty,len,bound,eq⟩

def Evidence (p : JSONStringEscapes.Program) :=
  Output p (expected p) ∧ ∀ entry ∈ p.entries, Count (expected p) p.count entry

theorem evidence_iff {p} : Evidence p ↔ Verified p := by
  constructor
  · rintro ⟨run,counts⟩
    exact ⟨_,output.mp run,fun e m => count.mp (counts e m),rfl⟩
  · rintro ⟨_,run,counts,rfl⟩
    exact ⟨output.mpr run,fun e m => count.mpr (counts e m)⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringEscapes.Pass strict src ↔ Accepted sys s JSONStringEscapes.lexAll JSONStringEscapes.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONEscapesFile
