import ObjectCallbackFrames
import Test262ArrayBlocks
import Test262JoinSplit

/-! Script observations of arguments, ordinary callback this, and inert
built-in objects. Nothing in this grammar can change a prototype, inspect
the global object's properties, write a formal, or execute dynamic code.
Date, RegExp, Error, EvalError and RangeError support identity, branded tags, ordinary
prototype checks, length and indexed data. Their other state is opaque. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

abbrev V := Objects.Value

structure Entry where
  call : Invocation
  receiver : V
  arguments : ObjectId
  deriving Lean.ToExpr

structure State where
  base : ArrayScripts.State
  arguments : List ObjectId := []
  entered : List Entry := []
  deriving Lean.ToExpr

abbrev Realm := Heap State

def project (h : Realm) : ArrayScripts.Realm := ⟨h.nodes,h.extra.base⟩
def merge (h : Realm) (next : ArrayScripts.Realm) : Realm :=
  ⟨next.nodes,{h.extra with base := next.extra}⟩
def effects (h : Realm) : SearchEffects.Realm := ⟨h.nodes,{base := h.extra.base}⟩
def lifted {α : Type} (h : Realm) (res : Option (α × ArrayScripts.Realm)) :
    Option (α × Realm) := res.map fun (x,t) => (x,merge h t)
def liftResult {α : Type} (h : Realm) (res : Option (Outcome SearchEffects.State α)) :
    Option (Outcome State α) := res.map fun (x,t) => (x,merge h (SearchEffects.project t))

def lookup (h : Realm) (id : String) := ArrayScripts.lookup (project h) id
def bindName (h : Realm) (id : String) (v : V) := merge h (ArrayScripts.declare (project h) id v)
def remember (s : State) (i : ObjectId) (v : V) : State :=
  {s with base := SearchScripts.remember s.base i v}
def box : Assign.Boxing State := Assign.freshBox SearchScripts.proto remember

def global : ObjectId := 12
def evalId : ObjectId := 13

inductive Brand where
  | date | regexp | error | rangeError | evalError
  deriving Repr, Lean.ToExpr

def Brand.prototype : Brand → ObjectId
  | .date => 14
  | .regexp => 15
  | .error => 16
  | .rangeError => 17
  | .evalError => 18

def methodName : Method → String
  | .every => "every"
  | .someOf => "some"
  | .forEach => "forEach"
  | .find => "find"
  | .findIndex => "findIndex"
  | .findLast => "findLast"
  | .findLastIndex => "findLastIndex"
  | .map => "map"
  | .filter => "filter"
  | .reduce => "reduce"
  | .reduceRight => "reduceRight"

def slot : Method → ObjectId
  | .every => 19
  | .someOf => 20
  | .forEach => 21
  | .find => 22
  | .findIndex => 23
  | .findLast => 24
  | .findLastIndex => 25
  | .map => 26
  | .filter => 27
  | .reduce => 28
  | .reduceRight => 29

def key (m : Method) := Key.string (Assignments.ascii (methodName m))
def methods : List Method :=
  [.every,.someOf,.forEach,.find,.findIndex,.findLast,.findLastIndex,.map,.filter,.reduce,.reduceRight]

def initial : Realm :=
  let h := SearchScripts.initial
  let plain := SearchScripts.plain
  let a := (h.node ArrayScripts.arrayProto).getD {}
  let props := methods.map (fun m => (key m, Descriptor.data (.object (slot m)) true false true))
  let t := h.setNode ArrayScripts.arrayProto {a with properties := props ++ a.properties}
  ⟨t.nodes ++ [plain,CallbackScripts.routine 1,plain,plain,plain,
      {prototype := some Brand.error.prototype},{prototype := some Brand.error.prototype}] ++ methods.map (fun _ => CallbackScripts.routine 1),
    {base := h.extra}⟩

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",methodName m] ⟨["Array","prototype"],methodName m,methodName m,1⟩ := by
  cases m <;> rfl

set_option maxHeartbeats 1400000 in
theorem installed (m : Method) :
    search initial ArrayScripts.arrayProto (key m) 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object (slot m)) true false true⟩) ∧
    initial.node (slot m) = some (CallbackScripts.routine 1) ∧
    CallbackScripts.Parser.method (methodName m) = some m := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

theorem branded_prototypes :
    initial.node evalId = some (CallbackScripts.routine 1) ∧
    initial.node Brand.date.prototype = some SearchScripts.plain ∧
    initial.node Brand.regexp.prototype = some SearchScripts.plain ∧
    initial.node Brand.error.prototype = some SearchScripts.plain ∧
    initial.node Brand.rangeError.prototype = some {prototype := some Brand.error.prototype} ∧
    initial.node Brand.evalError.prototype = some {prototype := some Brand.error.prototype} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def arguments (h : Realm) (vs : List V) : ObjectId × Realm :=
  let (i,t) := h.allocate (argumentRecord ArrayScripts.objectProto vs)
  (i,{t with extra := {t.extra with arguments := i :: t.extra.arguments}})

theorem fresh_arguments (h : Realm) (vs : List V) :
    h.node (arguments h vs).1 = none ∧
    (arguments h vs).2.node (arguments h vs).1 =
      some (argumentRecord ArrayScripts.objectProto vs) ∧
    (arguments h vs).2.extra.arguments = (arguments h vs).1 :: h.extra.arguments :=
  ⟨h.allocate_fresh (argumentRecord ArrayScripts.objectProto vs),
    h.node_allocate (argumentRecord ArrayScripts.objectProto vs),rfl⟩

def note (h : Realm) (e : Entry) : Realm :=
  {h with extra := {h.extra with entered := e :: h.extra.entered}}

def enter (strict : Bool) (h : Realm) (call : Invocation) : Option (Entry × Realm) := do
  let (receiver,t) ← bindThis box global strict h call.thisArg
  let (i,next) := arguments t call.args
  let e := Entry.mk call receiver i
  return (e,note next e)

inductive Enters (strict : Bool) (h : Realm) (call : Invocation) : Entry → Realm → Prop
  | mk : BindsThis box global h strict call.thisArg receiver t →
      arguments t call.args = (i,next) →
      Enters strict h call ⟨call,receiver,i⟩ (note next ⟨call,receiver,i⟩)

variable {h t : Realm} {strict : Bool} {call : Invocation} {e : Entry}

theorem enter_iff : enter strict h call = some (e,t) ↔ Enters strict h call e t := by
  constructor
  · intro ok
    obtain ⟨⟨receiver,mid⟩,bound,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .mk (bindThis_iff.mp bound) rfl
  · rintro @⟨receiver,mid,i,tail,bound,next⟩
    rw [enter,bindThis_iff.mpr bound]
    let state (p : ObjectId × Realm) :=
      let a := Entry.mk call receiver p.1
      some (a,note p.2 a)
    exact congrArg state next

theorem Enters.recorded (ok : Enters strict h call e t) :
    e.call = call ∧ t.node e.arguments = some (argumentRecord ArrayScripts.objectProto call.args) ∧
    ∃ mid, BindsThis box global h strict call.thisArg e.receiver mid ∧
      mid.node e.arguments = none ∧ t.extra.entered = e :: mid.extra.entered := by
  cases ok with
  | @mk receiver mid i next bound eq =>
    have facts := fresh_arguments mid call.args
    rw [eq] at facts
    refine ⟨rfl,facts.2.1,mid,bound,facts.1,?_⟩
    have saved : (arguments mid call.args).2.extra.entered = mid.extra.entered := rfl
    rw [eq] at saved
    exact congrArg (_ :: ·) saved

end JsProof.Test262.FrameScripts
