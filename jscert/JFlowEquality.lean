import FlowSpecs
import FlowBinaryEquality

/-!
Compare module equality directly with the BinaryScript Test262 machine.
Hiding module-only heap details is explicit. Two objects and nullish
operands require no facts about user code. For a mixed comparison only
the selected default-hint conversion needs to commute with the heap view.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.FlowBridge.Equality
open Flow
open Test262
open Objects.Conversion (IsPrimitive Operations)

theorem strict (x y : Val) : strictEqual x y = Test262.ObjectBox.strict x y := by
  cases x <;> cases y <;> try rfl
  case primitive.primitive a b =>
    cases a <;> cases b <;> try rfl
    case flag.flag a b => cases a <;> cases b <;> rfl
    case big.big a b =>
      change decide (a = b) =
        decide ((Objects.Value.primitive (.big a)) = .primitive (.big b))
      simp only [Objects.Value.primitive.injEq,Values.Datum.big.injEq]
  case primitive.object a _ => cases a <;> rfl
  case primitive.symbol a _ => cases a <;> rfl

theorem normalized (x : Val) : Loose.normalize x = BinaryScript.flagNumber x := by
  cases x with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem primitive (x y : Val) : Loose.comparePrimitive x y = BinaryScript.primitiveEq x y := by
  rw [Loose.comparePrimitive,BinaryScript.primitiveEq,normalized,normalized]
  cases BinaryScript.flagNumber x with
  | object => rfl
  | symbol =>
    cases BinaryScript.flagNumber y with
    | object => rfl
    | _ => exact congrArg some (strict _ _)
  | primitive a =>
    cases BinaryScript.flagNumber y with
    | object => rfl
    | symbol => cases a <;> exact congrArg some (strict _ _)
    | primitive b => cases a <;> cases b <;> first | rfl | exact congrArg some (strict _ _)

abbrev View := Flow.Heap → BinaryScript.World

def project (view : View) (p : Option (Objects.Outcome Flow.Slots Val)) : BinaryScript.Run :=
  p.map fun out => (out.1,view out.2)

def compatible (view : View) (op : Operations Flow.Slots) (sym : Nat)
    (h : Flow.Heap) : Loose.Route → Prop
  | .left i _ | .right _ i =>
    project view (Objects.Conversion.Exotic.run op sym h none (.object i)) =
      BinaryScript.coerce (view h) none (.object i)
  | _ => True

def reference (h : BinaryScript.World) (invert : Bool) : Loose.Route → BinaryScript.Run
  | .known b => some (.normal (flag (b != invert)),h)
  | .left i y => Objects.Compound.chain (BinaryScript.coerce h none (.object i))
      (fun a t => BinaryScript.finishEq t invert a y)
  | .right x i => Objects.Compound.chain (BinaryScript.coerce h none (.object i))
      (fun b t => BinaryScript.finishEq t invert x b)
  | .finish x y => BinaryScript.finishEq h invert x y

theorem routes (h : BinaryScript.World) (invert : Bool) (x y : Val) :
    reference h invert (Loose.route x y) = BinaryScript.loose h invert x y := by
  cases invert <;> cases x with
  | object i =>
    cases y with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | primitive d => cases d <;> cases y <;> rfl
  | symbol => cases y <;> rfl

theorem finalStep (view : View) (h : Flow.Heap) (inv : Bool) (x y : Val) :
    project view (Loose.finalStep inv x y h) = BinaryScript.finishEq (view h) inv x y := by
  rw [Loose.finalStep,primitive,BinaryScript.finishEq]
  cases BinaryScript.primitiveEq x y <;> rfl

theorem chain (view : View) (out : Option (Objects.Outcome Flow.Slots Val))
    (f : Val → Flow.Heap → Option (Objects.Outcome Flow.Slots Val))
    (g : Val → BinaryScript.World → BinaryScript.Run)
    (matchNext : ∀ v h, project view (f v h) = g v (view h)) :
    project view (out.bind fun c => c.bind f) = Objects.Compound.chain (project view out) g := by
  cases out with
  | none => rfl
  | some step =>
    obtain ⟨c,h⟩ := step
    cases c with
    | normal v => exact matchNext v h
    | _ => rfl

variable {view : View} {op : Operations Flow.Slots} {sym : Nat}
  {h : Flow.Heap} {inv : Bool} {x y : Val}

theorem projection {path : Loose.Route} (ok : compatible view op sym h path) :
    project view (Loose.computation op sym h inv path) = reference (view h) inv path := by
  cases path with
  | known => rfl
  | finish => exact finalStep ..
  | left i v | right v i =>
    rw [compatible] at ok
    rw [Loose.computation,reference,← ok]
    apply chain
    intro a t
    exact finalStep ..

theorem comparison (ok : compatible view op sym h (Loose.route x y)) :
    project view (Loose.computation op sym h inv (Loose.route x y)) =
      BinaryScript.loose (view h) inv x y :=
  (projection ok).trans (routes _ _ _ _)

variable {sys : Flow.Machine} {m : Module} {s : World} {out : Reply}
  {vm : BinaryComposition.Runtime} {u : BinaryScript.World}

/-- At an arbitrary pair of evaluated operands the two machines have
exactly the same visible results, including exceptional ones. The post
state on the source side also restores the enclosing frame and receiver. -/
theorem equal_execution (ready : Loose.Ready sys m op sym s (Loose.route x y))
    (ok : compatible view op sym s.heap (Loose.route x y)) :
    (∃ last, Runs sys (SourceConversion.binaryOp m (.loose inv) x y) s out
      {s with heap := last} ∧ view last = u) ↔
    ∃ c, Runs vm (BinaryComposition.equalPlan inv x y) (view s.heap) c u ∧
      out = Flow.Proxy.lift c := by
  constructor
  · rintro ⟨last,ran,rfl⟩
    obtain ⟨c,h,hit,rfl,same⟩ := (Loose.comparison_iff ready).mp ran
    cases same
    refine ⟨c,BinaryComposition.equality_iff.mpr ?_,rfl⟩
    rw [← comparison ok,hit]
    rfl
  · rintro ⟨c,ran,rfl⟩
    have hit := BinaryComposition.equality_iff.mp ran
    rw [← comparison ok,project] at hit
    obtain ⟨⟨a,h⟩,step,eq⟩ := Objects.Assign.map_some hit
    cases eq
    exact ⟨h,(Loose.comparison_iff ready).mpr ⟨a,h,step,rfl,rfl⟩,rfl⟩

end JsProof.JSCert.FlowBridge.Equality
