import Test262AsyncYieldStarSyntax

/-!
Each occurrence of a result literal and each thenable has a distinct reserved location. The admitted counter takes each arm at most once. Slot zero is the iterable, slot one its iterator and two the optional plain first result. Methods, getters and two pairs of resolving functions use disjoint handles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Objects (Key Object Descriptor)
open Values (Text)

def key (s : String) := Key.string (ascii s)
def iteratorKey (asyncMode : Bool) := Key.symbol (if asyncMode then 1 else 0)
def textValue (s : Text) := Objects.Value.primitive (.text s)
def accessor (fn : Nat) := Descriptor.accessor (some fn) none true true

def Setup.source (s : Setup) : Object :=
  let active := iteratorKey s.asyncMode
  match s.first with
  | .method .. => {properties := [(active,.fresh (.object 7))]}
  | .getters .. => {properties :=
    [(active,accessor 20),(iteratorKey (!s.asyncMode),accessor 21)]}

def Setup.iteratorObject (s : Setup) : Object :=
  let principal := (key s.method.name,accessor 23)
  let methods := if s.method == .next then [principal] else [(key "next",accessor 22),principal]
  {properties := (key "name",.fresh (textValue s.iterator)) :: methods}

def Setup.starter (s : Setup) : Object :=
  match s.first with
  | .getters .. => {}
  | .method _ v =>
    {properties := [(key "value",.fresh (textValue v)),(key "done",.fresh (.primitive (.flag false)))]}

def ResultObject.node (r : ResultObject) (first : Bool) : Object :=
  {properties := [(key "name",.fresh (textValue r.name)),
    (key "value",accessor (if first then 26 else 28)),
    (key "done",accessor (if first then 27 else 29))]}

def ResultObject.thenable (r : ResultObject) (first : Bool) : Object :=
  match r.wrapper with
  | some w => {properties := [(key "name",.fresh (textValue w.name)),
      (key "then",accessor (if first then 24 else 25))]}
  | none => {}

structure Invocation where
  fn : Nat
  receiver : Nat
  args : List Val
  deriving Repr, DecidableEq

structure Effects where
  events : List Event := []
  entered : List Invocation := []
  count : Nat := 0
  resolved : List (Nat × Nat) := []
  deriving Repr, DecidableEq

abbrev Heap := Objects.Heap Effects

def Setup.heap (s : Setup) : Heap :=
  {nodes := [s.source,s.iteratorObject,s.starter,s.answer1.node true,s.answer2.node false,
    s.answer1.thenable true,s.answer2.thenable false] ++ List.replicate 27 {},extra := {}}

def emit (h : Heap) (e : Event) := {h with extra := {h.extra with events := h.extra.events ++ [e]}}

def called (h : Heap) (fn recv : Nat) (args : List Val) :=
  {h with extra := {h.extra with entered := h.extra.entered ++ [Invocation.mk fn recv args]}}

def claimed : List (Nat × Nat) → Nat → Option Nat
  | [],_ => none
  | (a,r) :: rest,k => if a == k then some r else claimed rest k

def publish (h : Heap) (token result : Nat) : Heap :=
  if (claimed h.extra.resolved token).isSome then h else
    {h with extra := {h.extra with resolved := (token,result) :: h.extra.resolved}}

theorem published (h : Heap) (token result : Nat) (new : claimed h.extra.resolved token = none) :
    claimed (publish h token result).extra.resolved token = some result := by
  rw [publish,new]
  change (if token == token then some result else _) = _
  have yes : (token == token) = true := Nat.beq_refl _
  rw [yes]
  rfl

theorem first_wins (h : Heap) (token x y : Nat) :
    publish (publish h token x) token y = publish h token x := by
  cases hit : claimed h.extra.resolved token with
  | none =>
    conv => lhs; rw [publish,published h token x hit]
    rfl
  | some _ =>
    have ignored (v : Nat) : publish h token v = h := by rw [publish,hit]; rfl
    rw [ignored,ignored]

end JsProof.Test262.AsyncYieldStar
