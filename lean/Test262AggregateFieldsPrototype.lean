import Test262AggregateFieldsRun

/-!
A separate projection for direct prototype observations includes intrinsic name and message, both absent on the constructor projection. No own errors data property is installed on the prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateFields
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open Objects.Conversion (toStringKey)
open Objects.ErrorText (messageKey nameKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension Changed)
open ErrorIdentity (Target place seed Ready)


def full := (((Target.here.prototypeObject .aggregate).put messageKey (hidden (text []))).put
  nameKey (hidden (text (ascii "AggregateError"))))

def realm := seed.setNode p full
def reads :=
  Get noGetters realm ctor ErrorIdentity.prototypeKey (.object ctor) 1 (.normal (.object p),realm)

theorem attached : reads ∧ realm.node p = some full :=
  ⟨⟨_,.own (o:=Target.here.functionObject .aggregate)
    ((Heap.node_setNode_other seed (by decide : ctor ≠ p) full).trans
      (ErrorIdentity.linked .here .aggregate).1) rfl,.data⟩,
    Heap.node_setNode (ErrorIdentity.linked .here .aggregate).2.1 full⟩

theorem no_errors : reads ∧ ∃ o, realm.node p = some o ∧ o.own errorsKey = none :=
  ⟨attached.1,full,attached.2,rfl⟩

inductive Field where
  | message | name
  deriving Repr, Lean.ToExpr

def Field.key : Field → Text
  | .message => ascii "message"
  | .name => ascii "name"

def Field.actual : Field → Text
  | .message => []
  | .name => ascii "AggregateError"

theorem builtin (k : Field) :
    full.own (.string k.key) = some (hidden (text k.actual)) := by cases k <;> rfl

def inspect (k : Field) (e : Expected) := reads ∧ e.flags.matches ∧
  ∃ t, ErrorCause.Probe noGetters realm p k.key (text e.value) t ∧ Changed realm t p

theorem inspect_iff (k : Field) (e : Expected) :
    equalField (some e) (some k.actual) = true ↔ inspect k e := by
  rw [equalField,Bool.and_eq_true,decide_eq_true_eq,ErrorCause.matches_iff]
  constructor
  · rintro ⟨eq,attrs⟩
    have actual := builtin k
    rw [eq] at actual
    exact ⟨attached.1,attrs,ErrorCause.probe_at full attached.2 actual⟩
  · rintro ⟨_,attr,t,probe,_⟩
    obtain ⟨o,oSeen,oDesc⟩ := probe.1
    cases Option.some.inj (oSeen.symm.trans attached.2)
    have eq := (Descriptor.data.inj (Option.some.inj ((builtin k).symm.trans oDesc))).1
    exact ⟨Datum.text.inj (Objects.Value.primitive.inj eq),attr⟩

inductive Program where
  | cases (helper : Bool) (xs : List Test)
  | absentErrors
  | builtin (k : Field) (e : Expected)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .cases use _ => use
  | .absentErrors => false
  | .builtin _ _ => true

def approved (helper : Bool) (prog : Program) :=
  decide (prog.helper = helper) &&
    match prog with
    | .cases _ xs => xs.all Test.approved
    | .absentErrors => true
    | .builtin k e => equalField (some e) (some k.actual)

def Observed (helper : Bool) (prog : Program) :=
  prog.helper = helper ∧
    match prog with
    | .cases _ xs => ∃ t, Sequence seed xs t ∧ Ready t ∧ Extension seed t
    | .absentErrors => reads ∧ ∃ o, realm.node p = some o ∧ o.own errorsKey = none
    | .builtin k e => inspect k e

theorem approved_iff : approved helper prog = true ↔ Observed helper prog := by
  unfold approved Observed
  rw [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases prog with
  | cases => exact accepted_iff ErrorIdentity.ready _
  | absentErrors => exact ⟨fun _ => no_errors,fun _ => rfl⟩
  | builtin k e => exact inspect_iff k e

end JsProof.Test262.AggregateFields
