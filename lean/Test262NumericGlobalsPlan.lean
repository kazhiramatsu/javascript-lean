import Test262NumericGlobalsRealm

/-!
Each Script operates on the same receiver except the two separate ordinary conversion objects. A later assignment overwrites the existing well-known-symbol property. User-defined functions returning values are freshly allocated after every counter reset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
open JsProof.Objects.Conversion (valueOfKey toStringKey)

inductive Setup where
  | empty | ordinaryThrows | accessor | poisoned
  deriving Repr, DecidableEq, Lean.ToExpr

def Setup.heap : Setup → Store
  | .empty => realm (ordinary [])
  | .ordinaryThrows => realm (ordinary [(valueOfKey,.fresh (.object 6))])
                            (ordinary [(toStringKey,.fresh (.object 7))])
  | .accessor => realm (ordinary [(symbolKey,.accessor (some 10) none false false)])
  | .poisoned => realm (ordinary [(valueOfKey,.fresh (.object 8)),
                                 (toStringKey,.fresh (.object 9))])

inductive Invalid where
  | number | text | boolean | symbol | object
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | symbol | left | right | getter | throws | rejects (v : Invalid) | object | returnsSymbol
  | counts (v : Datum) (expected : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Action.receiver : Action → V
  | .symbol => .symbol 1
  | .right => .object 4
  | _ => .object 3

def hint : List V := [Conversion.Exotic.argument (some .number)]

def Action.setup (h : Store) : Action → Store × Option V
  | .symbol | .left | .right | .getter => (h,none)
  | .throws => (h,some (.object 10))
  | .object => (h,some (.object 11))
  | .returnsSymbol => (h,some (.object 12))
  | .rejects .number => (h,some (.primitive (.number (.ofNat 42))))
  | .rejects .text => (h,some (.primitive (.text [])))
  | .rejects .boolean => (h,some (.primitive (.flag true)))
  | .rejects .symbol => (h,some (.symbol 0))
  | .rejects .object =>
    let (id,t) := h.allocate (ordinary [])
    (t,some (.object id))
  | .counts d _ =>
    let (id,t) := h.allocate {}
    ({t with extra := {t.extra with active := some (id,d), called := .posZero}},some (.object id))

def Action.install (q : Action) (h : Store) : Option Store :=
  match q.setup h with
  | (t,none) => some t
  | (t,some v) => assign t v

def Installed (q : Action) (h start : Store) :=
  match q.setup h with
  | (t,none) => t = start
  | (t,some v) => Objects.Set getter t 3 symbolKey v (.object 3) 2 (.normal true,start)

theorem installed_iff : Action.install q h = some start ↔ Installed q h start := by
  rw [Action.install,Installed]
  cases q.setup h with
  | mk t v =>
    cases v with
    | none => exact Option.some.injEq .. |>.to_iff
    | some _ => exact assigned

def Action.events (before : Store) (afterSetup : Store) : Action → List Event
  | .symbol | .rejects _ => before.extra.events
  | .left => ⟨6,.object 3,[]⟩ :: before.extra.events
  | .right => ⟨7,.object 4,[]⟩ :: ⟨1,.object 4,[]⟩ :: before.extra.events
  | .getter => ⟨10,.object 3,[]⟩ :: before.extra.events
  | .throws => ⟨10,.object 3,hint⟩ :: before.extra.events
  | .object => ⟨11,.object 3,hint⟩ :: before.extra.events
  | .returnsSymbol => ⟨12,.object 3,hint⟩ :: before.extra.events
  | .counts .. => ⟨before.nodes.length,.object 3,hint⟩ :: afterSetup.extra.events

def Action.expected (start : Store) : Action → Objects.Completion Bool
  | .throws | .getter | .left | .right => .throwValue (.object start.nodes.length)
  | .counts _ b => .normal b
  | _ => .typeError

def Action.counter (h : Store) : Action → Number
  | .counts .. => .ofNat 1
  | _ => h.extra.called

def Action.allocation (start : Store) (q : Action) (t : Store) : Bool :=
  match q with
  | .left | .right | .throws | .getter => decide (t.node start.nodes.length = some freshError)
  | .object => decide (t.node start.nodes.length = some singleton)
  | _ => decide (t.nodes.length = start.nodes.length)

def Action.checks : Action → Nat
  | .counts .. => 2
  | _ => 1

structure Program where
  kind : Predicate
  start : Setup
  actions : List Action
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.probes (p : Program) := p.actions.foldl (fun count q => count+q.checks) 0

end JsProof.Test262.NumericGlobals
