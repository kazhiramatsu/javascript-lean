import Test262TemporalISOResolutionData

/-!
Specify the three stopping points after preparing a date record. Syntactically invalid month codes stop strictly earlier, inside the lookup loop. A successful date is outside this fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)

variable {S : Type} {w : World S} {r : Realm} {f : Family} {i : ObjectId}
  {xs : Bag} {q : Trial} {code : Fault}

/-- Check required fields in spec order. Only after confirming that they
    exist can the code contradict the numeric month or the ISO calendar. -/
inductive Resolved (f : Family) (q : Trial) : Fault → Prop where
  | missing : required f q.fields = false → Resolved f q .type
  | conflict : required f q.fields = true → month q.fields = none → Resolved f q .range
  | invalid {m} : required f q.fields = true → month q.fields = some m →
      q.reject = true → (date q.fields m).valid = false → Resolved f q .range

def resolve (f : Family) (q : Trial) : Option Fault :=
  if required f q.fields then
    match month q.fields with
    | none => some .range
    | some m => if q.reject && !(date q.fields m).valid then some .range else none
  else some .type

theorem resolved (out : resolve f q = some code) : Resolved f q code := by
  unfold resolve at out
  cases h : required f q.fields with
  | false => rw [h] at out; cases out; exact .missing h
  | true =>
    rw [ite_eq_left h] at out
    cases m : month q.fields with
    | none => rw [m] at out; cases out; exact .conflict h m
    | some n =>
      rw [m] at out
      dsimp only at out
      split at out
      · next bad =>
        rw [Bool.and_eq_true,Bool.not_eq_true'] at bad
        cases out
        exact .invalid h m bad.1 bad.2
      · cases out

/-- Reading a syntactically malformed monthCode ends the trace before
    any year conversion or options lookup. -/
structure Malformed (w : World S) (i : ObjectId) (f : Family) (xs : Bag) : Prop where
  order : ∃ suffix, keys f = leading f ++ .monthCode :: suffix
  prior : Access w i xs (leading f)
  last : TemporalTypes.Seen w i .monthCode (TemporalTypes.lookup .monthCode xs)
  invalid : ∃ s, TemporalTypes.lookup .monthCode xs = some (.text s) ∧ parseCode s = none

def early (f : Family) (xs : Bag) :=
  supported f && scan xs (leading f) && malformed xs

theorem stopped (xsOk : Stored r xs i w) (root : Clean r w) (bad : early f xs = true) :
    Malformed w i f xs := by
  rw [early,Bool.and_eq_true,Bool.and_eq_true] at bad
  exact ⟨cut bad.1.1,reads xsOk root bad.1.2,xsOk.read root _,malformed_text bad.2⟩

def accepts (f : Family) (q : Trial) :=
  shape f q.fields &&
    (if early f q.fields then decide (q.expected = .range)
     else scan q.fields (keys f) && decide (resolve f q = some q.expected))

theorem missing_first (q : Trial) (h : required f q.fields = false) :
    resolve f q = some .type := by rw [resolve,h]; rfl

theorem conflict_later (h : Resolved f q .range) : required f q.fields = true := by
  cases h with
  | conflict yes _ | invalid yes _ _ _ => exact yes

end JsProof.Test262.TemporalISOResolution
