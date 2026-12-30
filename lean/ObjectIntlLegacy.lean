import ObjectIntlConstruction
import ObjectDefineProperty
import ObjectHasInstanceWalk

/-!
ECMA-402 §§11 and 16, normative optional constructor mode.
OrdinaryHasInstance is called directly by Chain and Unwrap. The
customizable InstanceofOperator is deliberately absent here. Only the
receiver slot, constructor prototype and well-known fallback path
participate. No fallback symbol is shared across realms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Legacy
inductive Family where
  | date | number
  deriving DecidableEq, Repr, Lean.ToExpr

def Family.service : Family → Service
  | .date => .dateTime
  | .number => .number

def Family.name (f : Family) := f.service.name

structure Ops (S : Type) where
  ctor : ObjectId
  ordinary : HasInstance.Ops S
  legacy : SymbolId
  lookup : Heap S → ObjectId → Key → Option (Outcome S Value)

variable {S A : Type}

def stored (created : ObjectId) := Descriptor.data (.object created) false false false

def use (o : Ops S) (x : Value) (created : ObjectId) (linked : Bool) (h : Heap S) :
    Option (Outcome S Value) :=
  if linked then
    match x with
    | .object i => Properties.applyOne .object h i (.symbol o.legacy) (.full (stored created))
    | _ => none
  else some (.normal (.object created),h)

/-- The constructor has already made a fresh initialized instance.
The NewTarget test uses the incoming argument, prior to defaulting. -/
def chain (o : Ops S) (enabled : Bool) (target : Option ObjectId)
    (self : Value) (created : ObjectId) (h : Heap S) : Option (Outcome S Value) :=
  if enabled && target.isNone then
    Outcome.after (HasInstance.run o.ordinary h (.object o.ctor) self) (use o self created)
  else some (.normal (.object created),h)

def resolve (o : Ops S) (i : ObjectId) (linked : Bool) (h : Heap S) :=
  if linked then o.lookup h i (.symbol o.legacy) else some (.normal (.object i),h)

def unwrap (o : Ops S) (enabled : Bool) (f : Family) (slots : Slots) (self : Value)
    (h : Heap S) : Option (Outcome S Value) :=
  if enabled then
    match self with
    | .object i =>
      if slots i f.name then some (.normal self,h)
      else Outcome.after (HasInstance.run o.ordinary h (.object o.ctor) self) (resolve o i)
    | _ => some (.typeError,h)
  else some (.normal self,h)

def method (o : Ops S) (enabled : Bool) (f : Family) (slots : Slots) (self : Value)
    (args : List Value) (h : Heap S) (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :=
  Outcome.after (unwrap o enabled f slots self h) fun v u => enter slots f.name v args u k

variable {o : Ops S} {f : Family} {h u : Heap S} {i created : ObjectId} {slots : Slots}
  {v : Value} {enabled : Bool}

theorem constructed (o : Ops S) (enabled : Bool) (target : ObjectId)
    (v : Value) (created : ObjectId) (h : Heap S) :
    chain o enabled (some target) v created h = some (.normal (.object created),h) :=
  by cases enabled <;> rfl

theorem unlinked (no : HasInstance.ResultOf o.ordinary h (.object o.ctor) v (.normal false,h)) :
    chain o enabled none v created h = some (.normal (.object created),h) := by
  cases enabled with
  | false => rfl
  | true => rw [chain,HasInstance.run_iff.mpr no]; rfl

theorem linked (yes : HasInstance.ResultOf o.ordinary h (.object o.ctor) (.object i) (.normal true,u)) :
    chain o true none (.object i) created h =
      Properties.applyOne .object u i (.symbol o.legacy) (.full (stored created)) := by
  rw [chain,HasInstance.run_iff.mpr yes]
  rfl

theorem branded (ok : slots i f.name = true) :
    unwrap o enabled f slots (.object i) h = some (.normal (.object i),h) := by
  cases enabled with
  | false => rfl
  | true => rw [unwrap,ok]; rfl

theorem inherited (no : slots i f.name = false)
    (yes : HasInstance.ResultOf o.ordinary h (.object o.ctor) (.object i) (.normal true,u)) :
    unwrap o true f slots (.object i) h = o.lookup u i (.symbol o.legacy) := by
  rw [unwrap,no,HasInstance.run_iff.mpr yes]; rfl

theorem rejects {args} (observed : unwrap o enabled f slots v h = some (.normal x,u))
    (absent : initialized slots f.name x = false) (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    method o enabled f slots v args h k = some (.typeError,u) := by
  rw [method,observed]
  exact reject (args:=args) (h:=u) absent _ k

end JsProof.Objects.Intl.Legacy
