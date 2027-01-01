import JSourceStringMatched
import JSourceStringModelTests

/-! A Test262-style script that exercises a hit and a miss. The complete
original helper judgment, including its lexer and parser, is paired with
both allocated JSCert derivations. No external number premise remains
for either index. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

open JsProof.Test262 (script LexedWith)
open JsProof.Test262.DataViewNumericScan (lexCut)

theorem ByteIndex.resolved_literal {s name : Text} (resolved : Resolves (.literal (.text s)) name) :
    name = s := by
  obtain ⟨_,d,target,rendered,_⟩ := resolved
  change some (Datum.text s) = some d at target
  cases target
  change (if Strings.allowed s then some (Objects.Completion.normal s) else none) =
    some (.normal name) at rendered
  split at rendered
  · exact (Objects.Completion.normal.inj (Option.some.inj rendered)).symm
  · contradiction

theorem ByteIndex.literal {p : Setup} {i : Nat} {v : Datum}
    (checked : ByteIndex.Checked p (.same (.literal (.text (ByteIndex.digits i))) v))
    (clean : ByteIndex.Unwritten p i) (arith : ByteIndex.Arithmetic i) :
    ByteIndex.ReadAt p (ByteIndex.digits i) v ∧
    ByteIndex.Matched p i v (StringIndex.property p.text (Assign.indexKey i)) := by
  obtain ⟨name,key,get,paired⟩ := ByteIndex.checked_read checked
  have eq := ByteIndex.resolved_literal key
  subst name
  refine ⟨get,?_⟩
  rcases paired i rfl arith with exactMatch | field
  · exact exactMatch
  · exact False.elim (clean _ _ field.field rfl)

def ByteIndex.secondHalf := "\nassert.sameValue(v['0'],'a');assert.sameValue(v['2'],undefined);"
def ByteIndex.scriptText := ByteIndex.box ++ ByteIndex.secondHalf
def ByteIndex.tokens : JsProof.Test262.Lex.Tokens :=
  match lexCut ByteIndex.box ByteIndex.secondHalf ByteIndex.scriptText with
  | .ok ts => ts
  | _ => []

def ByteIndex.program : JsProof.Test262.StringExotic.Program :=
  ⟨⟨true,[97,98],none⟩,[.same (.literal (.text [48])) (.text [97]),
    .same (.literal (.text [50])) .undef]⟩

theorem ByteIndex.scanned :
    lexCut ByteIndex.box ByteIndex.secondHalf ByteIndex.scriptText = .ok ByteIndex.tokens := by
  rfl

theorem ByteIndex.parsed_script :
    JsProof.Test262.StringExotic.parse ByteIndex.tokens = some ByteIndex.program := by
  rfl

theorem ByteIndex.evaluated : ByteIndex.Verified false ByteIndex.program :=
  ByteIndex.verified_iff.mpr (verified (by decide +kernel))

theorem ByteIndex.script :
    (∀ strict, Pass false [] strict (JsProof.Test262.script strict ByteIndex.scriptText)) ∧
    ByteIndex.Matched ByteIndex.program.setup 0 (.text [97]) (some (StringIndex.data 97)) ∧
    ByteIndex.Matched ByteIndex.program.setup 2 .undef none := by
  have valid := ByteIndex.evaluated
  constructor
  · intro strict
    exact ⟨ByteIndex.box,ByteIndex.secondHalf,ByteIndex.tokens,ByteIndex.program,
      ⟨"",ByteIndex.scriptText,by rw [String.empty_append],rfl,ByteIndex.scanned⟩,
      ByteIndex.parsed_script,rfl,ByteIndex.verified_iff.mp valid⟩
  · have tests := valid.tested
    have untouched (j : Nat) : ByteIndex.Unwritten ByteIndex.program.setup j := by
      intro _ _ h
      contradiction
    cases tests with
    | cons first rest =>
      cases rest with
      | cons second _ =>
        have firstRead := (ByteIndex.literal first (untouched 0) ByteIndex.zero).2
        have secondRead := (ByteIndex.literal second (untouched 2) ByteIndex.two).2
        rw [indexUnit _ (by decide) (by decide)] at firstRead
        rw [indexAbsent _ (by decide) (by decide)] at secondRead
        exact ⟨firstRead,secondRead⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.resolved_literal
#print axioms JsProof.JSCert.Source.ByteIndex.literal
#print axioms JsProof.JSCert.Source.ByteIndex.scanned
#print axioms JsProof.JSCert.Source.ByteIndex.parsed_script
#print axioms JsProof.JSCert.Source.ByteIndex.evaluated
#print axioms JsProof.JSCert.Source.ByteIndex.script
