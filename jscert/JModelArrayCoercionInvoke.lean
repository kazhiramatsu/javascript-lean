import JModelArrayCoercionSetup
import FlowClassOrdinaryTag
import FlowClassLineage

/-!
Conversion hooks have a fixed receiver and no actual arguments. Record
the selected hint before executing the body, including when it throws.
Inherited valueOf uses object coercion and inherited toString executes
the ordinary branding and tag path.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.GeneratorMeta (V)
open Test262.ArrayCoercion (Memory Body Reply Book inert ordinary mark realm tagging body
  intrinsicValue intrinsicText find hooks calling callable harnessProto)
open ArrayLengthVM (Run run_iff)
open Flow.Linear (machine effect fetch insist sequence)
variable {h t : Memory} {fn self : V} {args : List V} {out : Reply}

def response : Body → Job V
  | .give d => .done (.normal (.primitive d))
  | .fresh => (alloc ordinary).bind fun i => .done (.normal (.object i))
  | .raise s => .done (.throwValue (.primitive (.text s)))
  | .sentinel =>
    let fields := [(GeneratorMeta.key "message",Descriptor.fresh (GeneratorMeta.str ""))]
    (alloc {prototype := some harnessProto,properties := fields}).bind fun i =>
      .done (.throwValue (.object i))

theorem responded (b : Body) (h : Memory) : effect (response b) h = some (body h b) := by
  cases b <;> rfl

theorem keeps_log (b : Body) (h : Memory) : (body h b).2.extra = h.extra := by
  cases b <;> rfl

theorem tag_reads : Flow.OrdinaryTag.Reads machine tagging get := by
  intro i k v h a t
  rw [Flow.Linear.runs_iff,gets]
  rfl

def inheritedValue (self : V) : Job V :=
  Flow.ObjectEffect.normal (Flow.PrototypeGraph.coerce realm self) fun i => .done (.normal (.object i))

def choose (f : Nat) (self : V) : Job V :=
  .read fun h =>
  if f = intrinsicValue then .write (mark h .number) (inheritedValue self)
  else if f = intrinsicText then .write (mark h .string)
    (Flow.OrdinaryTag.compile tagging get self)
  else match find f h.extra.active.value with
    | some b => .write (mark h .number) (response b)
    | none => fetch (find f h.extra.active.string) fun b => .write (mark h .string) (response b)

def invoke : V → V → List V → Job V
  | .object f,r,args => .read fun h =>
    insist (decide (r = .object h.extra.active.id) && args.isEmpty) (choose f r)
  | _,_,_ => .blocked "non-object method"

theorem invoked (fn self args h) : effect (invoke fn self args) h = calling h fn self args := by
  cases fn with
  | primitive | symbol => rfl
  | object f =>
    rw [invoke,effect,Flow.Linear.test,calling]
    dsimp only
    apply Flow.Linear.continue_eq
    intro guard
    rw [choose,effect]
    by_cases first : f = intrinsicValue
    · rw [ite_eq_left first,ite_eq_left first,effect,inheritedValue,Flow.ObjectEffect.normal,
        sequence,Flow.PrototypeGraph.coerce_effect]
      cases Lineage.coerce realm (mark h .number) self with
      | none => rfl
      | some pair => obtain ⟨status,t⟩ := pair; cases status <;> rfl
    rw [ite_eq_right first,ite_eq_right first]
    by_cases second : f = intrinsicText
    · rw [ite_eq_left second,ite_eq_left second,effect,
        Flow.Linear.effect_of_implements (Flow.OrdinaryTag.compiled tag_reads self)]
    rw [ite_eq_right second,ite_eq_right second]
    cases find f h.extra.active.value with
    | some b => exact responded b _
    | none =>
      cases find f h.extra.active.string with
      | none => rfl
      | some b => exact responded b _

theorem supplied (ran : Run (invoke fn self args) h out) :
    self = .object h.extra.active.id ∧ args = [] ∧ ∃ f, fn = .object f ∧ Run (choose f self) h out := by
  rw [run_iff] at ran
  cases fn with
  | primitive | symbol => cases ran
  | object f =>
    rw [invoke,effect,Flow.Linear.test] at ran
    obtain ⟨_,ok,last⟩ := Assign.bind_some_iff.mp ran
    have passed := GeneratorMeta.guarded ok
    rw [Bool.and_eq_true] at passed
    obtain ⟨receiver,empty⟩ := passed
    exact ⟨of_decide_eq_true receiver,(by cases args <;> first | rfl | cases empty),f,rfl,run_iff.mpr last⟩

theorem recorded (b : Body) (hint : Conversion.Hint)
    (ran : Run (response b) (mark h hint) out) :
    out.2.extra.log = hint :: h.extra.log ∧ out.2.extra.active = h.extra.active := by
  rw [run_iff,responded] at ran
  cases ran
  rw [keeps_log]
  exact ⟨rfl,rfl⟩

def engine : Flow.Coercion.Methods Book Empty Empty :=
  ⟨fun i k => get i k (.object i),callable,invoke⟩

theorem conversion : Flow.Coercion.Models machine engine hooks := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h a t
    rw [Flow.Linear.runs_iff]
    change effect (get i k (.object i)) h = _ ↔ _
    rw [gets]
    rfl
  · intro v self args h a t
    rw [Flow.Linear.runs_iff]
    change effect (invoke v self args) h = _ ↔ _
    rw [invoked]
    rfl

end JsProof.JSCert.Registered.ArrayConversionVM
