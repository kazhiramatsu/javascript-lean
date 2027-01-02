import FlowClassRegExpResultBuild

/-! The same allocation and definition rules build the outer result and nested named groups. The next initializer sees allocations and writes from all earlier entries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpResult.ResultFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe observe_iff)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)

variable {A : Type} {f : A → Build Descriptor} {b : Builder A}

def fillPlan (f : A → Build Descriptor) (i : ObjectId) : List (Key × A) → Build Unit
  | [] => .done ()
  | (k,a) :: rest => .read fun x => fetch (x.heap.node i) fun o =>
    insist (decide (o.own k = none)) <|
    (f a).bind fun d => .read fun y =>
      .write (y.withHeap (y.heap.setNode i (o.put k d))) (fillPlan f i rest)

theorem fill_effect (same : ∀ a x, effect (f a) x = b x a) (i fs x) :
    effect (fillPlan f i fs) x = (fill b i fs x).map Flow.Linear.Commands.receipt := by
  induction fs generalizing x with
  | nil => rfl
  | cons pair fs ih =>
    obtain ⟨k,a⟩ := pair
    rw [fillPlan,effect,fill]
    apply Flow.Linear.Gate.found
    intro o
    by_cases absent : o.own k = none
    case neg =>
      rw [ite_eq_right absent,decide_eq_false absent]
      rfl
    rw [ite_eq_left absent,decide_eq_true absent,insist,ite_eq_left rfl]
    apply Flow.Linear.Gate.value (same a x)
    intro d y
    exact ih _

def object (f : A → Build Descriptor) (fs : List (Key × A)) : Build ObjectId :=
  (heap.embed (allocate (proto 0))).bind fun i =>
  (fillPlan f i fs).bind fun _ => .done i

theorem object_effect (same : ∀ a x, effect (f a) x = b x a) (fs x) :
    effect (object f fs) x = literal b x fs := by
  rw [object,sequence]
  change (effect ((fillPlan f _ fs).bind _) _) = _
  rw [sequence,fill_effect same,literal]
  dsimp only [heap]
  cases fill b (x.heap.allocate (proto 0)).1 fs (x.withHeap (x.heap.allocate (proto 0)).2) <;> rfl

theorem object_iff (same : ∀ a x, effect (f a) x = b x a) {fs x i t} :
    Runs machine (object f fs) x i t ↔ Literal b x fs i t := by
  rw [Flow.Linear.runs_iff,object_effect same]
  refine ⟨built,?_⟩
  rintro ⟨u,allocated,_,_,filled⟩
  have done {fs x t} (steps : Filled b i fs x t) : fill b i fs x = some t := by
    induction steps with
    | done => rfl
    | next node absent made _ ih =>
      rw [fill,node,Option.bind_eq_bind,Option.bind_some,ite_eq_left absent,made]
      exact ih
  rw [literal,allocated]
  dsimp only
  rw [done filled]
  rfl

def field : Entry → Build Descriptor
  | .ordinary c => property c
  | .named fs => (object property fs).bind fun i => .done (.fresh (.object i))

theorem field_effect (a x) : effect (field a) x = entry x a := by
  cases a with
  | ordinary c => exact property_effect c x
  | named fs =>
    rw [field,sequence,object_effect property_effect,entry]
    cases literal cell x fs <;> rfl

end JsProof.Test262.RegExpResult.ResultFlow
