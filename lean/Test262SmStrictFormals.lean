import Test262SmStrictFormalsDynamic

/-!
The test either compiles a function containing a declaration, expression or setter, or directly evaluates a call to the Function constructor. No generated body executes. A diagnostic is only successful for the actual case selected by the input predicates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFormals
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)
open Negative.Bindings (Parameter Definition boundNames arity CorrectArity simple simple_iff Simple distinct_iff signatureOk Signature)

open SmStrictSyntax (Oracle Recognized compiled checkAll Verified)

def creates (q : Request) : Option Bool := do
  guard (q.test != .trueValue)
  let x ← analyze dynamic q.code
  let f ← generated x.args
  pure (f.invalid == q.test.detects)

def Builds (q : Request) :=
  (q.test != .trueValue) = true ∧ ∃ x f, Decoded dynamic q.code x ∧ Parsed x.args f ∧
    (f.Legal ↔ q.test.detects = false) ∧ ∀ h, Executed q.code x f h

theorem builds_iff (q : Request) : creates q = some true ↔ Builds q := by
  constructor
  · intro ok
    obtain ⟨_,gate,ok⟩ := unpack ok
    obtain ⟨x,code,ok⟩ := unpack ok
    obtain ⟨f,made,result⟩ := unpack ok
    have read := SmStrictSyntax.decoded_iff.mp code
    have cmp := SmStrictSyntax.bool_iff.mp result
    exact ⟨guarded gate,x,f,read,generated_source made,by rw [← legal_iff f,cmp],executed read made⟩
  · rintro ⟨allow,x,f,code,_,prediction,all⟩
    have made := (all FunctionNew.start).1
    rw [← legal_iff f] at prediction
    have eq : f.invalid = q.test.detects := by
      cases h : f.invalid <;> cases k : q.test.detects <;> rw [h,k] at prediction <;> first
      | rfl | exact Bool.noConfusion (prediction.mp rfl) | exact Bool.noConfusion (prediction.mpr rfl)
    exact GeneratorMeta.repack
      (show guard ((q.test != .trueValue) = true) = some () from by rw [allow];rfl)
      (GeneratorMeta.repack (SmStrictSyntax.decoded_iff.mpr code)
        (GeneratorMeta.repack made (SmStrictSyntax.bool_iff.mpr eq)))

def oracle : Oracle := fun q =>
  if q.test.evaluates then creates q else compiled functionForm Form.invalid q

def Checked (q : Request) :=
  if q.test.evaluates then Builds q else Recognized functionForm Form.Legal q

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  unfold oracle Checked
  split
  · exact builds_iff _
  · exact SmStrictSyntax.recognized_iff legal_iff _

def approved := checkAll oracle
def Runs := Verified Checked

theorem approved_iff {p : Program} : approved p = true ↔ Runs p :=
  SmStrictSyntax.verified_iff correct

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


theorem Pass.every {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p ≠ [] ∧
      ∀ r ∈ SmStrictSyntax.requested p, Checked r := by
  obtain ⟨ts,p,spelling,read,more,_,steps⟩ := ok
  exact ⟨ts,p,spelling,read,more,steps.each⟩

end JsProof.Test262.SmStrictFormals
