import Test262AnnexEscapeCall
import Test262SymbolIdentity

/-!
Project the ordinary receiver and hook slots reachable by these closed callbacks. A fresh script row resets both obj and log. The preceding receiver is unreachable after the assignment. The symbol argument is distinct from every well-known symbol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeHooks
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature)
open Assignments (ascii)

inductive Order where
  | string | skip | retry
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Input where
  | exotic (poisonString poisonValue : Text) (answer : Option Text)
  | symbol
  | raises
  | order (mode : Order)
  deriving Repr, Lean.ToExpr

inductive Hook where
  | string | value | exotic
  deriving Repr, DecidableEq

def Hook.id : Hook → ObjectId
  | .string => 5
  | .value => 6
  | .exotic => 7

def Hook.args : Hook → List V
  | .exotic => [Conversion.Exotic.argument (some .string)]
  | _ => []

def Hook.slot : Hook → Key
  | .string => Conversion.toStringKey
  | .value => Conversion.valueOfKey
  | .exotic => .symbol Symbols.Constant.toPrimitive.id

def Hook.field (f : Hook) := (f.slot,Descriptor.fresh (.object f.id))

def Input.receiver : Input → V
  | .symbol => .symbol 512
  | _ => .object 4

def Input.literal (x : Input) : Object :=
  {prototype := some 0
   properties := match x with
    | .symbol => []
    | .exotic .. => [Hook.string.field,Hook.value.field,Hook.exotic.field]
    | .raises => [Hook.string.field]
    | .order .skip => [(Hook.string.slot,.fresh (.primitive .null)),Hook.value.field]
    | .order _ => [Hook.string.field,Hook.value.field]}

structure Journal where
  calls : List Hook := []
  log : Text := []

abbrev Store := Heap Journal
abbrev Answer := Outcome Journal V

def initial (x : Input) : Store :=
  ⟨[{},fn 0 "" 0,fn 1 "Test262Error" 1 [hidden "prototype" (.object 3) true false],
    {prototype := some 0,properties := [hidden "constructor" (.object 2) true]},
    x.literal,fn 1 "toString" 0,fn 1 "valueOf" 0,fn 1 "[Symbol.toPrimitive]" 0],{}⟩

def record (h : Store) (f : Hook) (suffix : Text := []) : Store :=
  {h with extra := ⟨h.extra.calls ++ [f],h.extra.log ++ suffix⟩}

def error (s : Text) : Object :=
  {prototype := some 3,properties := [(key "message",.fresh (.primitive (.text s)))]}

def fresh (h : Store) (node : Object) (abrupt : Bool := false) : Answer :=
  let (i,t) := h.allocate node
  (if abrupt then .throwValue (.object i) else .normal (.object i),t)

def reply (h : Store) : Input → Hook → Option Answer
  | .exotic s _ _, .string => some (fresh (record h .string) (error s) true)
  | .exotic _ s _, .value => some (fresh (record h .value) (error s) true)
  | .exotic _ _ none, .exotic => some (fresh (record h .exotic) (fn 1 "" 0))
  | .exotic _ _ (some s), .exotic =>
      some (.normal (.primitive (.text s)),record h .exotic)
  | .raises, .string => some (fresh (record h .string) (error []) true)
  | .order .retry, .string =>
      some (fresh (record h .string (ascii "toString")) {prototype := some 0})
  | .order .string, .string => some (.normal .undef,record h .string (ascii "toString"))
  | .order _, .value => some (.normal .undef,record h .value (ascii "valueOf"))
  | _, _ => none

def findHook (v : V) : Option Hook :=
  if v = .object 5 then some .string
  else if v = .object 6 then some .value
  else if v = .object 7 then some .exotic
  else none

def deny : Calls Journal := fun _ _ _ h => (.typeError,h)

def conversion (x : Input) : Conversion.Operations Journal where
  get h i k := Objects.get deny h i k (.object i) h.nodes.length
  callable _ v := (findHook v).isSome
  call h f self args := do
    let method ← findHook f
    if self = .object 4 ∧ args = method.args then reply h x method else none

def ops (x : Input) : Strings.Ops Journal where
  conversion := conversion x
  codec := ⟨fun _ => none, fun _ => none, fun _ => none⟩
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

theorem receiver {m : Hook} (hit : (conversion x).call h (.object m.id) self args = some out) :
    self = .object 4 ∧ args = m.args ∧ reply h x m = some out := by
  have found : findHook (.object m.id) = some m := by cases m <;> rfl
  change ((findHook (.object m.id)).bind fun f =>
    if self = .object 4 ∧ args = f.args then reply h x f else none) = _ at hit
  rw [found] at hit
  dsimp only [Option.bind] at hit
  split at hit
  next ok => exact ⟨ok.1,ok.2,hit⟩
  next => contradiction

theorem fresh_effects (h : Store) (o : Object) :
    h.node h.nodes.length = none ∧
    (fresh h o b).2.node h.nodes.length = some o ∧
    (∀ j old, h.node j = some old → (fresh h o b).2.node j = some old) :=
  ⟨h.allocate_fresh o,h.node_allocate o,fun _ _ hit => Heap.allocate_preserves hit _⟩

end JsProof.Test262.AnnexEscapeHooks
