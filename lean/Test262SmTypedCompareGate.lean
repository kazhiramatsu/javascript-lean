import Test262SmTypedFillGate
import Test262TypedSortGateEntry
import ObjectTypedSortSchedule
import Test262ProxyCreateAllocate

/-!
A class constructor has a call internal method. A callable Proxy keeps its target's call capability. Neither needs to be invoked to sort an empty typed array. Prove this for every permitted comparator schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCompare
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open SmClassEnvironments (throws)
open SmSuperSpread (number)
open SmTypedLoop (Literal Visits Completed drain)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (target targetId callbackId firstId secondId)
open TypedArrayBrands (enter comparatorOK)
open TypedSortGate (entry)
open TypedArrays.Order (Query Allowed Access compareAll InOrder)

inductive Expr where
  | nil | zero | yes | symbol | object | array
  | undef | arrow | max | cls | proxy
  deriving Lean.ToExpr, DecidableEq

def l := SmTypedHook.layout 0
def cap := TypedArrays.Capacity.live 0

-- Two plain slots are already reserved. Distinct object identities for
-- the array, arrow, Math.max, class, function target and proxy follow.
def env := ((((((l.store cap).push .array).push .concise).push .concise).push .function).push
    .function).push .function

def Expr.value : Expr → V
  | .nil => .primitive .null
  | .zero => num 0
  | .yes => flag true
  | .symbol => .symbol 21
  | .object => .object firstId
  | .array => .object (secondId+1)
  | .undef => .undef
  | .arrow => .object (secondId+2)
  | .max => .object (secondId+3)
  | .cls => .object (secondId+4)
  | .proxy => .object (secondId+6)

def Expr.callable : Expr → Bool
  | .arrow | .max | .cls | .proxy => true
  | _ => false

def Expr.accepts (e : Expr) := decide (e = .undef) || e.callable

def cloak : ProxyCreate.Creation := ⟨.constructor,.object .function,.object .empty⟩
def hidden := ProxyCreate.allocate (ProxyCreate.start .plain) .function .empty .constructor .constructor

theorem proxy_created :
    ProxyCreate.Creates (ProxyCreate.start .plain) cloak (.ok hidden) ∧
    hidden.2.shape hidden.1 = some .constructor ∧
    ProxyCreate.Shape.constructor.canCall = env.callable Expr.proxy.value :=
  ⟨ProxyCreate.create_iff.mp rfl,rfl,rfl⟩

theorem capability (e : Expr) :
    env.callable e.value = e.callable ∧ comparatorOK env [e.value] = e.accepts := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem class_callable :
    env.constructible Expr.cls.value = true ∧ env.callable Expr.cls.value = true :=
  ⟨rfl,rfl⟩

theorem unreachable (qs : List Query) (ok : Allowed [] qs) : qs = [] := by
  cases qs with
  | nil => rfl
  | cons q _ => cases (ok q (.head _)).1

theorem no_comparisons (k : ArraySort.Keyer) (S : Type) (callback : Access S) (seed : S)
    (qs : List Query) (allowed : Allowed [] qs) :
    compareAll k callback seed qs = some ([],seed) ∧ InOrder k [] [] := by
  cases unreachable qs allowed
  exact ⟨rfl,TypedArrays.Order.order_iff.mp rfl⟩

def accepts : Option Expr → Bool
  | none => true
  | some e => e.accepts

def args : Option Expr → List V
  | none => []
  | some e => [e.value]

theorem allowed_iff (x : Option Expr) : comparatorOK env (args x) = accepts x := by
  cases x with | none => rfl | some e => exact (capability e).2

def gate (x : Option Expr) :=
  TypedArrayBrands.call env (.object (entry false).id) target (args x)

def dispatch (xs : List V) := enter env target xs .comparator

theorem method (x : Option Expr) : gate x = dispatch (args x) := by rfl

theorem reached (x : Option Expr) (ok : accepts x = true) :
    gate x = none ∧ TypedArrays.validate env.slots env.load target =
      .normal (l.record cap) ∧ (l.record cap).length = some 0 := by
  rw [method,dispatch,enter,allowed_iff,ok]
  exact ⟨rfl,rfl,rfl⟩

theorem rejected (x : Option Expr) (bad : accepts x = false) :
    gate x = some (.fail .comparator) ∧
    ∀ v, enter env v (args x) .comparator = some (.fail .comparator) := by
  have no := (allowed_iff x).trans bad
  exact ⟨(method x).trans (TypedArrayBrands.comparison_first no),
    fun _ => TypedArrayBrands.comparison_first no⟩

end JsProof.Test262.SmTypedCompare
