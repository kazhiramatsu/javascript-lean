import Test262AsyncYieldMethodObserve
import Test262AsyncYieldMethodPrefix

/-!
The complete observable history up to the first observer. Promise forwarding consumes an additional reaction after the comparison in the return cases. A momentary unhandled marker in the throw case is cleared by adoption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open GeneratorMeta (V flag num)

def beforePath : Form → List Task
  | .caught .next => [.record 0 1,.explicit 0]
  | .caught .leave => [.record 0 1,.enter,.unwrapped 3,.passthrough,.record 3 2,.explicit 3]
  | .caught .raise => [.record 0 1,.enter,.record 3 2,.passthrough,.explicit 3]
  | .rawPromise => [.record 0 1]
  | .missingReturn =>
    [.record 0 1,.enter,.convert 7,.adopt 4 1,.unwrapped 3,.missing 3]
  | .nullReturn => [.record 0 1,.enter,.unwrapped 3,.adopt 4 1,.missing 3]
  | .nullThrow => [.record 0 1,.enter,.adopt 4 1,.forward 1 7]
  | .emptyArray => [.wrap,.adapter]

def following : Form → List Task
  | .caught .next | .rawPromise => [.signal 2]
  | .caught _ => [.signal 5]
  | .missingReturn | .nullReturn => [.forward 1 9,.signal 2]
  | .nullThrow => [.signal 3]
  | .emptyArray => []

def checkSlot : Form → Nat
  | .caught .next | .rawPromise => 1
  | .nullThrow => 2
  | _ => 4

def checkOutcome : Form → Async.Outcome
  | .caught .next | .rawPromise | .emptyArray => .fulfilled (packet 0)
  | .nullThrow => .rejected (.object 5)
  | _ => .fulfilled (packet 1)

def checkpointJob (f : Form) : Job :=
  let op := if f = .emptyArray then Task.emptyDone else .check (checkSlot f)
  (op,checkOutcome f)

def history (f : Form) : List Task := beforePath f ++ ((checkpointJob f).1 :: following f)
def budget (f : Form) := (beforePath f).length + ((following f).length+1)

def trace : Form → List Event
  | .caught .next => firstEvents ++ [.thrown token,.caught token]
  | .caught op => firstEvents ++
    [.invoke op .undef,.readDone 2,.readValue 2,.thrown token,.caught token]
  | .rawPromise | .missingReturn => firstEvents
  | .nullReturn => firstEvents ++ [.getReturn]
  | .nullThrow => firstEvents ++ [.getThrow,.close,.getReturn]
  | .emptyArray => [.adapter]

def results : Form → List Reply
  | .caught .next => [.item token true]
  | .caught _ => [.item .undef false,.item token true]
  | .rawPromise => [.item innerPromise false]
  | .missingReturn => [.item (num 1) false,.item (num 3) true]
  | .nullReturn => [.item (num 1) false,.item (num 2) true]
  | .nullThrow => [.item (num 1) false,.failure protocolError]
  | .emptyArray => [.item .undef true]

def observations : Form → List V
  | .caught _ => [token]
  | .rawPromise => [innerPromise]
  | .missingReturn => [num 3,flag true]
  | .nullReturn => [num 2,flag true,num 1]
  | .nullThrow => [typeErrorConstructor,num 1,num 1]
  | .emptyArray => []

def finalHeap (f : Form) : Store :=
  if f = .emptyArray then polluted (trace f) else realm f (trace f)

def beforeState (f : Form) : State :=
  {heap := finalHeap f,replies := results f,path := beforePath f}

def checkpoint (f : Form) : World :=
  (AsyncPrefix.walk (driver ⟨f,[]⟩) (beforePath f).length).getD ⟨{heap := realm f},{}⟩

theorem arrive (p : Program) :
    AsyncPrefix.walk (driver p) (beforePath p.form).length = some (checkpoint p.form) := by
  obtain ⟨f,e⟩ := p
  cases f with
  | caught op => cases op <;> rfl
  | _ => rfl

theorem independent (p : Program) :
    (driver p).run (budget p.form) =
      (driver p).engine.run (checkpoint p.form) ((following p.form).length+1) :=
  AsyncPrefix.walk_run (arrive p) _

theorem beforeCheck (f : Form) :
    (checkpoint f).tasks.queue = [checkpointJob f] ∧
    (checkpoint f).data = beforeState f ∧
    (checkpoint f).tasks.unhandled = [] := by
  cases f with
  | caught op => cases op <;> exact ⟨rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

theorem identity :
    (checkpoint .rawPromise).tasks.lookup 3 =
      some (.settled (.fulfilled (.scalar (.text (GeneratorMeta.ascii "unwrapped value"))))) ∧
    (checkpoint .rawPromise).data.replies = [.item innerPromise false] := ⟨rfl,rfl⟩

theorem unhandled_temporarily :
    (AsyncPrefix.walk (driver ⟨.nullThrow,[]⟩) 2).map (fun w => w.tasks.unhandled) = some [4] ∧
    (AsyncPrefix.walk (driver ⟨.nullThrow,[]⟩) 3).map (fun w => w.tasks.unhandled) = some [] :=
  ⟨rfl,rfl⟩

end JsProof.Test262.AsyncYieldMethod
