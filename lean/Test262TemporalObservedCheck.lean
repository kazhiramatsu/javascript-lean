import Test262TemporalObservedRead
import Test262TemporalInvalidInvoke
import Test262TemporalTypesArray

/-!
The callable and both brands come from the same Temporal realm.
Expected labels are compared only after the independent option
evaluation has selected an error and a complete read sequence.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

def Program.site (p : Program) : TemporalInvalid.Site := ⟨p.first.input.family,p.method⟩

def Program.kind (p : Program) : Options.Kind :=
  (TemporalOptions.method p.method).getD .display

def Program.auxiliary (p : Program) : Bool :=
  if p.kind = .difference then TemporalInvalid.initialized p.site.family p.other
  else p.other.isNone

def Program.labels (p : Program) : List Objects.Value :=
  p.expected.map fun s => .primitive (.text s)

def recorded (p : Program) : Bool :=
  match diagnose p.kind p.site.family p.bag with
  | some (_,log,_) => agrees (log.map Event.label) p.expected
  | none => false

def check (p : Program) : Bool :=
  p.site.target.admitted && p.site.op.proto &&
  decide (TemporalOptions.method p.method = some p.kind) &&
  decide (p.site.family ≠ .duration) &&
  TemporalInvalid.appropriate p.site.family p.first.input && p.auxiliary &&
  decide (p.labels.length ≤ Arrays.maxLength) && recorded p

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  member : p.site.op.proto = true
  kind : TemporalOptions.method p.method = some p.kind
  scope : p.site.family ≠ .duration
  input : TemporalInvalid.appropriate p.site.family p.first.input = true
  other : p.auxiliary = true
  size : p.labels.length ≤ Arrays.maxLength
  matchLog : ∃ q events err, Rejection p.kind p.site.family p.bag q events err ∧
    events.map Event.label = p.expected

variable {p : Program}

theorem checked (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨admitted,member⟩,kind⟩,scope⟩,input⟩,other⟩,size⟩,log⟩ := ok
  refine ⟨TemporalBuiltin.listed admitted,member,kind,scope,input,other,size,?_⟩
  unfold recorded at log
  split at log
  · rename_i q events err h
    exact ⟨q,events,err,diagnose_iff.mp h,agrees_iff.mp log⟩
  · cases log

theorem Checked.mismatch {q events err} (ok : Checked p)
    (wrong : Rejection p.kind p.site.family p.bag q events err)
    (ne : events.map Event.label ≠ p.expected) : False := by
  obtain ⟨_,_,_,yes,eq⟩ := ok.matchLog
  exact ne ((congrArg (List.map Event.label) (wrong.unique yes).2.1).trans eq)

end JsProof.Test262.TemporalObserved
