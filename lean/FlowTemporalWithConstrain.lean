import FlowTemporalWithRegulate

/-!
A rejecting update can reach
this normal continuation exactly when the selected input fits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

variable {edit : Update} {x : Selection} {rest : Plan S}

theorem fits_iff : (reject && x.overflows) = false ↔
    (reject = true → x.requested = x.chosen ∧ x.day ≤ x.width) := by
  constructor
  · intro ok yes
    rw [yes,Bool.true_and] at ok
    exact Selection.inBounds ok
  · intro valid
    apply Bool.eq_false_iff.mpr
    intro no
    obtain ⟨yes,bad⟩ := Bool.and_eq_true_iff.mp no
    obtain ⟨same,le⟩ := valid yes
    exact (Selection.tooLarge bad).elim (fun diff => diff same) (Nat.not_lt_of_ge le)

def constrain (p : Params) (v : DateValue) (edit : Update) (reject : Bool) (z : DateValue)
    (rest : Plan S) : Plan S :=
  select p v edit fun x =>
    before (fun _ _ => (reject && x.overflows) = false) <|
      resolveDate p (x.adjust (edit.merged v p.system p.kind) p.kind) z rest

theorem constrain_iff :
    Pass (constrain p v edit reject z rest) w a t b ↔
      Applied edit v p.system p.kind reject (.normal z) ∧ Pass rest w a t b := by
  rw [constrain,select_iff]
  constructor
  · rintro ⟨sup,complete,x,h,run⟩
    obtain ⟨fit,checked⟩ := before_iff.mp run
    obtain ⟨built,passed⟩ := resolveDate_iff.mp checked
    exact ⟨⟨sup,complete,.returned h (fits_iff.mp fit) built⟩,passed⟩
  · rintro ⟨⟨sup,complete,result⟩,passed⟩
    cases result with
    | returned h fit built =>
      exact ⟨sup,complete,_,h,before_iff.mpr ⟨fits_iff.mpr fit,resolveDate_iff.mpr ⟨built,passed⟩⟩⟩

def answer (p : Params) (v : DateValue) (edit : Update) (reject : Bool) : Option Answer := do
  let fields := edit.merged v p.system p.kind
  let x ← fields.select p.system p.kind
  if reject && x.overflows then some .rangeError
  else (x.adjust fields p.kind).propose p.system p.kind |>.map .normal

theorem determined {out : Answer}
    (applied : Applied edit v p.system p.kind reject out) :
    answer p v edit reject = some out := by
  rw [answer]
  cases applied.outcome with
  | rejected h bad =>
    exact Assign.bind_some_iff.mpr ⟨_,selected_iff.mpr h,by
      rw [Bool.true_and,ite_eq_left (exceeds h bad)]⟩
  | returned h fit built =>
    exact Assign.bind_some_iff.mpr ⟨_,selected_iff.mpr h,by
      rw [fits_iff.mpr fit]
      exact congrArg (Option.map Answer.normal) (proposed built)⟩

end JsProof.Test262.TemporalWith
