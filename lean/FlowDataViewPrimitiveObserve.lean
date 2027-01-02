import FlowDataViewPrimitiveRead

/-!
Match the exact constructor of a thrown object by ordinary property lookup.
A successful read inspects the recorded bytes without consuming a write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewPrimitiveComposition
open Objects Objects.DataViews DataViewPrimitive Flow.Linear
open DataViewBytes (World Event)
open DataViewFlow (Trace)
variable {p : DataViewPrimitive.Program} {w u : World} {id : ObjectId} {t : Test}
  {r : Reply} {e : Event} {ts : List Test} {events : List Event} {evidence : Evidence}
  {slot : Slot} {strict : Bool}


def readResult : Except Failure Access → Code World Event
  | .error why => .done (.failed why)
  | .ok a => insist (!a.op.write) (DataViewBytesComposition.load a)

theorem result_eq (w : World) (result : Except Failure Access) :
    effect (readResult result) w = (observe w result).map (fun value => (value,w)) := by
  cases result with
  | error => rfl
  | ok a =>
    rw [readResult,observe]
    cases a.op.write with
    | true => rfl
    | false =>
      change effect (DataViewBytesComposition.load a) w = _
      rw [DataViewBytesComposition.load_eq]
      cases inspect a.span a.op.format w.writes <;> rfl

def constructor (h : ResultHeap) (i : ObjectId) : Code World (Option ObjectId) :=
  (snapshot h (get i constructorKey)).bind fun outcome =>
    match outcome with
    | some (.normal (.object n),_) => .done (some n)
    | _ => .done none

theorem constructor_eq (w : World) (h : ResultHeap) (i : ObjectId) :
    effect (constructor h i) w = some (actualCtor h i,w) := by
  rw [constructor,sequence,snapshot_eq,get_eq,actualCtor]
  cases Objects.get noGetter h i constructorKey (.object i) 2 with
  | none => rfl
  | some pair =>
    obtain ⟨c,_⟩ := pair
    cases c with
    | normal v => cases v <;> rfl
    | _ => rfl

def verdict (h : ResultHeap) :
    Expected → Except DataViews.Error Objects.Value → Code World Bool
  | .value n,.ok v => .done (Properties.same v (.primitive (.big n)))
  | .range,.error .rangeError | .typeError,.error .typeError => .done true
  | .raised err,.error (.thrown (.object i)) =>
      (constructor h i).bind fun observed => .done (decide (observed = some err.ctor))
  | _,_ => .done false

theorem verdict_eq (w : World) (h : ResultHeap) (expected : Expected)
    (actual : Except DataViews.Error Objects.Value) :
    effect (verdict h expected actual) w = some (accepts h expected actual,w) := by
  cases actual with
  | ok => cases expected <;> rfl
  | error why =>
    cases why with
    | thrown v =>
      cases v <;> cases expected <;> first
        | rfl
        | rw [verdict,sequence,constructor_eq]; rfl
    | _ => cases expected <;> rfl

def trial (id : ObjectId) (t : Test) : Code World (Reply × Event) :=
  .read fun w =>
    (isolate () (getter w id t)).bind fun answer =>
      let reply := answer.1.1
      (readResult answer.1.2).bind fun event =>
        (verdict reply.2 t.expected event.reply).bind fun success =>
          insist success (.done (reply,event))

end JsProof.Test262.DataViewPrimitiveComposition
