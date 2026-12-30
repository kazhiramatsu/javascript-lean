import Test262ShadowGateCheck

/-!
Model the explicit null-prototype specifier, the three conversion
functions and the count variable. Function and error objects carry
identity, operation and error-class information in the projected event
log. Only the reachable first throw after a count reset is observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)

inductive KeyKind where
  | value | string | exotic
  deriving Repr, DecidableEq, Lean.ToExpr

def KeyKind.key : KeyKind → Key
  | .value => Conversion.valueOfKey
  | .string => Conversion.toStringKey
  | .exotic => .symbol 1

structure Job where
  op : KeyKind
  testError : Bool
  deriving Repr, DecidableEq

structure Visit where
  id : ObjectId
  job : Job
  receiver : V
  args : List V
  error : ObjectId
  deriving Repr, DecidableEq

structure Meter where
  marks : List ObjectId
  jobs : List (ObjectId × Job) := []
  count : Nat := 0
  events : List Visit := []
  deriving Repr, DecidableEq

abbrev Store := Heap Meter
def host : Store := ⟨initial.nodes,{marks := initial.extra}⟩
def marked (h : Store) (v : V) := validate ⟨h.nodes,h.extra.marks⟩ v

def spec := host.nodes.length
def specifier : V := .object spec
def receiver : V := .object fresh
def start := (host.allocate {}).2

def lookup (i : ObjectId) : List (ObjectId × Job) → Option Job
  | [] => none
  | (j,m)::xs => if i = j then some m else lookup i xs

def method (h : Store) : V → Option Job
  | .object i => lookup i h.extra.jobs
  | _ => none

def unused : Calls Meter := fun _ _ _ h => (.typeError,h)

def funObject : Object := {prototype := some 1}
def provision (h : Store) (job : Job) : Store :=
  let (i,t) := h.allocate funObject
  {t with extra.jobs := (i,job)::h.extra.jobs}

def prepare (h : Store) (job : Job) : Option Store := do
  let t := provision h job
  let (.normal true,u) ← Objects.set unused t spec job.op.key (.object h.nodes.length) specifier 1
    | none
  return u

def raised (h : Store) (job : Job) (fn : ObjectId) (self : V) (args : List V) : Outcome Meter V :=
  let (id,t) := h.allocate {prototype := some 0}
  let next : Visit := ⟨fn,job,self,args,id⟩
  let metered := {h.extra with count := h.extra.count + (if job.testError then 1 else 1000), events := next :: h.extra.events}
  (.throwValue (.object id),{t with extra := metered})

def call (h : Store) (callee self : V) (args : List V) : Option (Outcome Meter V) := do
  let .object fn := callee | none
  let job ← method h callee
  return raised h job fn self args

def hooks : Strings.Ops Meter :=
  { codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
    conversion := ⟨fun h i k => get unused h i k (.object i) 1,
      fun h f => (method h f).isSome,call⟩
    toPrimitive := 1
    isRegExp := fun _ _ => none }

def reset (h : Store) := {h with extra.count := 0}

theorem setup (ok : prepare h job = some t) :
    Objects.Set unused (provision h job) spec job.op.key (.object h.nodes.length)
      specifier 1 (.normal true,t) := by
  unfold prepare at ok
  dsimp only at ok
  obtain ⟨⟨c,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal b =>
    cases b with
    | false => cases rest
    | true => cases rest;exact set_iff.mpr hit

theorem source_free (h : Store) (x : V) (bad : asText x = none) (yes : marked h receiver = true) :
    check marked hooks h .evaluate false receiver x .undef = some (.typeError,h) :=
  Checked.execution (.source yes bad)

theorem supplied (h : Store) (job : Job) (self : V) (args : List V) :
    call (provision h job) (.object h.nodes.length) self args =
      some (raised (provision h job) job h.nodes.length self args) := by
  have found : method (provision h job) (.object h.nodes.length) = some job := by
    change lookup _ ((h.nodes.length,job)::h.extra.jobs) = some job
    rw [lookup,ite_eq_left rfl]
  unfold call
  dsimp only
  rw [found]
  rfl

theorem effects (h : Store) (k : KeyKind) (f : ObjectId) (self : V) (args : List V) :
    let res := raised h ⟨k,true⟩ f self args
    let e := h.nodes.length
    res.1 = .throwValue (.object e) ∧ h.node e = none ∧
    res.2.extra.count = h.extra.count + 1 ∧
    res.2.extra.events = ⟨f,⟨k,true⟩,self,args,e⟩ :: h.extra.events ∧
    res.2.extra.marks = h.extra.marks ∧
    ∀ i o, h.node i = some o → res.2.node i = some o :=
  ⟨rfl,h.allocate_fresh {prototype := some 0},rfl,rfl,rfl,
    fun _ _ hit => Heap.allocate_preserves hit {prototype := some 0}⟩

end JsProof.Test262.ShadowGate
