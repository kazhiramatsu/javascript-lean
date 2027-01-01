import FlowTemporalTypesDuration

/-!
A prior conversion failure bypasses the options operation completely.
Otherwise an option TypeError means that *every* continuation is
rejected. The actual fault selects the allocation realm. The
assertion's expected kind is compared only after the inherited
constructor has been read on the freshly thrown object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict given : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

variable {f : Fault}

def fault (s : Site) (x : V) : Stage → Code S Fault
  | .range => .done .range
  | .proceed => seq (ensure (wrong (parameter s) x)) (.done .type)

theorem fault_iff : Runs sys (fault s x out) w f t ↔ Terminated s x w out f ∧ w = t := by
  constructor
  · intro ran
    cases out with
    | range => cases ran; exact ⟨.first (fun _ _ => rfl),rfl⟩
    | proceed =>
      obtain ⟨wrongType,result⟩ := TemporalInvalidComposition.test_step.mp ran
      cases result
      exact ⟨terminates w wrongType .proceed,rfl⟩
  · rintro ⟨stop,rfl⟩
    cases stop with
    | first => exact .done
    | option rejected =>
      have no : Options.acceptable (parameter s) x = false := by
        apply (Options.type_gate w.heap).mpr
        intro A next
        have result := rejected A next
        exact AfterOperand.options.inj result
      exact TemporalInvalidComposition.test_step.mpr ⟨(Bool.not_eq_true' _).mpr no,.done⟩

theorem determined (stopped : Terminated s x w out f) : stageError out = f := by
  cases stopped <;> rfl

def caughtAs (r : TemporalInvalid.Realm) (e : TypeErrorInfo) (s : Site) (x : V)
    (expected : Fault) (out : Stage) : Code S Unit :=
  (fault s x out).bind fun actual =>
    seq (TemporalInvalidComposition.catchRange (errors r e actual))
      (ensure (decide (actual = expected)))

theorem caught_iff : Runs sys (caughtAs r e s x f out) w () t ↔
    Terminated s x w out f ∧ Caught r e w t f := by
  rw [caughtAs,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨stopped,rfl⟩ := fault_iff.mp first
    obtain ⟨_,read,checked⟩ := seq_iff.mp tail
    obtain ⟨ok,rfl⟩ := ensure_iff.mp checked
    cases of_decide_eq_true ok
    exact ⟨stopped,TemporalInvalidComposition.catch_iff.mp read⟩
  · rintro ⟨stopped,got⟩
    exact ⟨_,_,fault_iff.mpr ⟨stopped,rfl⟩,seq_iff.mpr ⟨_,TemporalInvalidComposition.catch_iff.mpr got,
      ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

theorem early (x : V) (w : World S) :
    Trace (fault s x .range) w .range w := trace_iff.mpr .done

theorem no_wrong_fault (bad : stageError out ≠ f) :
    ¬ Trace (caughtAs r e s x f out) w () t :=
  fun ran => bad (determined (caught_iff.mp (trace_iff.mp ran)).1)

end JsProof.Test262.TemporalTypesComposition
