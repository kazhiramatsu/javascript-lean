import Test262RelationMethodSyntax

/-!
The projection includes distinct DummyError and harness constructor slots, the callable Function.prototype, the inherited intrinsic and the plain object F. Only projected callback paths may run. A duplicate checked getter or unsupported dispatch marks the store invalid and cannot witness an expected throw. The two observed arguments properties agree in mapped and unmapped arguments objects for a function without formal parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

structure Event where
  fn : ObjectId
  receiver : V
  args : List V
  deriving Repr, DecidableEq

structure Memory where
  code : List (ObjectId × Code) := []
  events : List Event := []
  checked : Bool := false
  arguments : Option ObjectId := none
  valid : Bool := true
  symbol : Nat := 1
  deriving Repr

abbrev Store := Heap Memory

def errorObjects (base : ObjectId) : List Object :=
  [{prototype := some 10, properties := [(key "prototype",.data (.object (base+1)) true false false)]},
   {prototype := some 9, properties := [(key "constructor",RelationOrder.prop (.object base))]}]

def initial : Store :=
  ⟨(RelationOrder.initial false).nodes ++ errorObjects 22 ++ errorObjects 24 ++
    [{prototype := some 9}],{}⟩

def expression (h : Store) : Input → V × Store
  | .primitive d => (.primitive d,h)
  | .array =>
    let (i,t) := h.allocate {prototype := some 11}
    (.object i,t)

def truth : V → Bool
  | .primitive d => d.truth
  | .symbol _ | .object _ => true

def response (h : Store) : Reply → Outcome Memory V
  | .value v => (.normal (.primitive v),h)
  | .symbol => (.normal (.symbol h.extra.symbol),{h with extra := {h.extra with symbol := h.extra.symbol+1}})
  | .object =>
    let (i,t) := h.allocate {prototype := some 9}
    (.normal (.object i),t)

def raise (h : Store) (fault : Fault) : Outcome Memory V :=
  let (i,t) := h.allocate {prototype := some (ctor fault + 1)}
  (.throwValue (.object i),t)

def enter (h : Store) (fn : ObjectId) (receiver : V) (args : List V) : Store :=
  {h with extra := {h.extra with events := ⟨fn,receiver,args⟩::h.extra.events}}

def fail (h : Store) : Outcome Memory V :=
  (.typeError,{h with extra := {h.extra with valid := false}})

def argumentsObject (arg : V) : Object :=
  {prototype := some 9, properties :=
    [(key "length",RelationOrder.prop (RelationOrder.num 1)),(key "0",.fresh arg)]}

def capture (h : Store) (arg : V) : Outcome Memory V :=
  let (i,t) := h.allocate (argumentsObject arg)
  (.normal .undef,{t with extra := {t.extra with arguments := some i}})

def mark (h : Store) (checked : Bool) : Store :=
  if checked then {h with extra := {h.extra with checked := true}} else h

def access (h : Store) (checked : Bool) (op : Getter) : Outcome Memory V :=
  if checked && h.extra.checked then fail h
  else match op with
    | .array => (.normal (.object 11),mark h checked)
    | .dummy => raise (mark h checked) .dummy
    | .harness => raise (mark h checked) .harness

def callback : Calls Memory := fun fn receiver args h =>
  let t := enter h fn receiver args
  match h.extra.code.lookup fn,args with
  | some (.getter check op),[] => access t check op
  | some .record,[v] => capture t v
  | some (.handler reply),[_] => response t reply
  | _,_ => fail t

def callable (h : Store) (i : ObjectId) :=
  i == method || i == 10 || (h.extra.code.lookup i).isSome

def lookup (h : Store) (i : ObjectId) (k : Key) :=
  get callback h i k (.object i) h.nodes.length

def ordinary : HasInstance.Ops Memory where
  callable := callable
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun h i => lookup h i (key "prototype")
  walk := HasInstance.ordinaryWalk

def invoke (h : Store) (fn i : ObjectId) (value : V) : Option (Outcome Memory Bool) :=
  if fn == method then HasInstance.run ordinary h (.object i) value
  else some (Outcome.map truth (callback fn (.object i) [value] h))

def ops : InstanceOps Memory where
  ordinary := ordinary
  handler := fun h i => lookup h i tag
  invoke := invoke

def run (h : Store) (arg : V) (i : ObjectId) :=
  ops.run h arg (.object i)

theorem read_iff {h i k out} : lookup h i k = some out ↔
    Get callback h i k (.object i) h.nodes.length out := get_iff.symm

theorem current :
    lookup initial 10 tag = some (.normal (.object method),initial) ∧
    lookup initial 10 (key "prototype") = some (.normal .undef,initial) ∧
    lookup initial 26 tag = some (.normal .undef,initial) := by
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.RelationMethod
