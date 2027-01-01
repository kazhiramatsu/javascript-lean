import FlowClassLineageOrdinary

/-! Calling Object on a primitive and constructing it via a
    subclass follow different boxing paths. The extra native
    constructors expose only their prototypes and data fields. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def box (m : Boxing.Mode) (vs : List V) : Code Answer :=
  (Flow.ObjectWrapper.compile realm m (vs.head?.getD .undef)).bind fun r =>
  .done (r.1.map Objects.Value.object)

theorem box_effect (m vs h) : effect (box m vs) h =
    (do
      let t ← Boxing.run realm h m (vs.head?.getD .undef)
      return (t.result.map Objects.Value.object,t.heap)) := by
  rw [box,sequence,Flow.ObjectWrapper.compiled]
  cases Boxing.run realm h m (vs.head?.getD .undef) <;> rfl

def forward (other : ObjectId) (vs : List V) : Code Answer :=
  if other == Brand.ordinary.ctor then box .construct vs
  else (select other Brand.ordinary.prototype).bind fun proto => box (.derived proto) vs

theorem forward_effect (other vs h) :
    effect (forward other vs) h = objectConstruction h other vs := by
  rw [forward,objectConstruction]
  cases other == Brand.ordinary.ctor with
  | true => exact box_effect .construct vs h
  | false =>
    have seen := select_effect other Brand.ordinary.prototype h
    unfold Reads at seen
    rw [ite_eq_right (by decide),sequence,seen]
    cases prototypeFor h other Brand.ordinary.prototype with
    | none => rfl
    | some proto => exact box_effect (.derived proto) vs h

def fallback (id : ObjectId) (ok : Bool) : Code Answer :=
  insist ok <|
  (load id (key "prototype")).bind fun
    | .object proto => (object (Boxing.blank proto)).bind fun x => .done (.normal x)
    | _ => .blocked "native constructor prototype"

theorem fallback_effect (id ok h) : effect (fallback id ok) h =
    (do
      guard ok
      let .object proto ← read h id (key "prototype") | none
      let (x,t) := allocate h (Boxing.blank proto)
      return (.normal x,t)) := by
  cases ok with
  | false => rfl
  | true =>
    have seen := loaded id (key "prototype") h
    unfold Reads at seen
    rw [fallback,insist,ite_eq_left rfl,sequence,seen]
    cases read h id (key "prototype") with
    | none => rfl
    | some v => cases v <;> rfl

def allowed (id : ObjectId) : List V → Bool
  | [] => id == extraCtor 1 || id == extraCtor 2
  | [.primitive (.number _)] => id == extraCtor 0
  | _ => false

def builtinBody (id : ObjectId) : List V → Code Answer
  | [v] =>
    if sameBrand v id then
      (Flow.PrototypeGraph.coerce realm v).bind fun r => .done (r.map Objects.Value.object)
    else fallback id (allowed id [v])
  | vs => fallback id (allowed id vs)

theorem builtin_effect (id vs h) : effect (builtinBody id vs) h = native h id vs := by
  cases vs with
  | nil => exact fallback_effect id (allowed id []) h
  | cons v vs =>
    cases vs with
    | cons v' vs => exact fallback_effect id (allowed id (v::v'::vs)) h
    | nil =>
      rw [builtinBody,native.eq_def]
      dsimp only
      cases sameBrand v id with
      | false => exact fallback_effect id (allowed id [v]) h
      | true =>
        rw [ite_eq_left rfl,sequence,Flow.PrototypeGraph.coerce_effect]
        cases Lineage.coerce realm h v with
        | none => rfl
        | some pair => cases pair; rfl

end JsProof.Test262.ObjectLineage.LineageFlow
