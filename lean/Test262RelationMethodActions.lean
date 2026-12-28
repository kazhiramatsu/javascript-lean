import Test262RelationMethodInstall
import Test262RelationMethodDispatch

/-!
Acceptance requires a real dispatch, an unpoisoned heap, the predicted event sequence and successful checks on the returned value, received argument object or thrown constructor. Order in the persistent event list is newest first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

open ComputedAccess (Steps fold fold_iff)

def predicted (h : Store) (subject : Target) (step : Step) (arg : V) : List Event :=
  let prior := h.extra.events
  let receiver := Objects.Value.object (targetId subject)
  let event := Event.mk h.nodes.length receiver
  match step.define with
  | .data _ => prior
  | .callable (.getter ..) =>
    match subject,step.left with
    | .functionProto,.primitive _ => prior
    | _,_ => event []::prior
  | .callable _ => event [arg]::prior

def data (h : Store) (i : ObjectId) (k : Key) (v : V) : Bool :=
  match lookup h i k with
  | some (.normal actual,_) => decide (actual = v)
  | _ => false

def thrown (h : Store) (fault : Fault) : Objects.Completion Bool → Bool
  | .typeError => fault == .type
  | .throwValue (.object id) => data h id (key "constructor") (.object (ctor fault))
  | _ => false

def captured (h : Store) (count length : Nat) (first : Datum) : Bool :=
  match h.extra.events,h.extra.arguments with
  | [event],some args =>
    count == 1 && decide (event.receiver = .object (targetId .plain)) &&
      data h args (key "length") (RelationOrder.num length) &&
      data h args (key "0") (.primitive first)
  | _,_ => false

def checks (h : Store) (r : Objects.Completion Bool) (expected : Expected) : Bool :=
  match expected,r with
  | .throws f,result => thrown h f result
  | .same b,.normal actual => b == actual
  | .asserted,.normal actual => actual && h.extra.checked
  | .captured count len first,.normal _ => captured h count len first
  | _,_ => false

def execute (subject : Target) (h : Store) (step : Step) : Option Store := do
  let before ← prepare h subject step.define
  let (arg,s) := expression before step.left
  let (r,t) ← run s arg (targetId subject)
  guard (t.extra.valid && decide (t.extra.events = predicted h subject step arg) &&
    checks t r step.expected)
  pure t

def Processed (subject : Target) (h : Store) (step : Step) (t : Store) :=
  ∃ before arg s r, Installed h subject step.define before ∧
    expression before step.left = (arg,s) ∧
    ops.Applied s arg (.object (targetId subject)) (r,t) ∧
    t.extra.valid = true ∧ t.extra.events = predicted h subject step arg ∧
    checks t r step.expected = true

theorem execute_iff {subject h step t} :
    execute subject h step = some t ↔ Processed subject h step t := by
  constructor
  · intro result
    obtain ⟨before,installed,rest⟩ := Assign.bind_some_iff.mp result
    cases value : expression before step.left with
    | mk arg s =>
      rw [value] at rest
      obtain ⟨⟨r,after⟩,hit,ok⟩ := Assign.bind_some_iff.mp rest
      by_cases pass : after.extra.valid && decide (after.extra.events = predicted h subject step arg) &&
          checks after r step.expected
      · simp only [guard,ite_eq_left pass,Option.bind_eq_bind,Option.bind_some,pure] at ok
        cases ok
        obtain ⟨⟨valid,log⟩,checked⟩ := show
            (t.extra.valid = true ∧ t.extra.events = predicted h subject step arg) ∧
              checks t r step.expected = true from by
            simpa only [Bool.and_eq_true,decide_eq_true_eq] using pass
        exact ⟨before,arg,s,r,prepare_iff.mp installed,value,InstanceOps.run_iff.mp hit,valid,log,checked⟩
      · simp only [guard,ite_eq_right pass,Option.bind_eq_bind,Option.bind_none,failure] at ok
        cases ok
  · rintro ⟨before,arg,s,r,installed,value,applied,valid,log,checked⟩
    refine Assign.bind_some_iff.mpr ⟨_,prepare_iff.mpr installed,?_⟩
    rw [value]
    refine Assign.bind_some_iff.mpr ⟨_,InstanceOps.run_iff.mpr applied,?_⟩
    simp only [guard,valid,log,checked,decide_true,Bool.and_true,ite_true,
      Option.bind_eq_bind,Option.bind_some,pure]

def check (p : Program) := (fold (execute p.target) initial p.steps).isSome

def Effects (p : Program) := ∃ last, Steps (Processed p.target) initial p.steps last

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases result : fold (execute p.target) initial p.steps with
    | none => rw [check,result] at ok; cases ok
    | some t => exact ⟨t,(fold_iff execute_iff).mp result⟩
  · rintro ⟨last,steps⟩
    rw [check,(fold_iff execute_iff).mpr steps]
    rfl

theorem Effects.each {p} (run : Effects p) {step} (item : step ∈ p.steps) :
    ∃ h t, Processed p.target h step t := by
  obtain ⟨last,steps⟩ := run
  exact Steps.each steps item

theorem Effects.checkedGetter {p} (done : Effects p) {step} (item : step ∈ p.steps)
    (isGetter : step.define = .callable (.getter true .dummy))
    (left : step.left = .array) :
    ∃ h t, Processed p.target h step t ∧
      t.extra.events = ⟨h.nodes.length,.object (targetId p.target),[]⟩::h.extra.events := by
  obtain ⟨h,t,r⟩ := done.each item
  refine ⟨h,t,r,?_⟩
  obtain ⟨_,arg,_,_,_,_,_,_,log,_⟩ := r
  rw [log]
  cases p.target <;> simp only [predicted,isGetter,left]

theorem Effects.skipped {p} (done : Effects p) {step} (item : step ∈ p.steps)
    (onProto : p.target = .functionProto)
    {flag op value} (isGetter : step.define = .callable (.getter flag op))
    (left : step.left = .primitive value) :
    ∃ h t, Processed p.target h step t ∧ t.extra.events = h.extra.events := by
  obtain ⟨h,t,r⟩ := done.each item
  refine ⟨h,t,r,?_⟩
  obtain ⟨_,arg,_,_,_,_,_,_,log,_⟩ := r
  rw [log,onProto]
  simp only [predicted,isGetter,left]

end JsProof.Test262.RelationMethod
