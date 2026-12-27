import Test262StringHookArguments

/-! A custom method either throws a fresh Test262Error or records its
actual this, arguments and call count before returning a distinct sentinel.
The installed function does not inspect any ambient String conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
open Objects
open StringScripts (State World)
open Strings.Protocol (Input)
open Values (Text Datum)

structure Observation where
  count : Option Nat
  length : Nat
  values : List Datum
  deriving Repr, Lean.ToExpr

inductive Body where
  | record (expected : Observation)
  | throwing | getter
  deriving Repr, Lean.ToExpr

structure Program where
  method : Strings.Protocol.Method
  subject : Text
  extra : Datum := .undef
  body : Body
  deriving Repr, Lean.ToExpr

def target := Objects.Value.object 23
def sentinel := Objects.Value.object 24
def closure := Objects.Value.object 25

def Program.input (p : Program) : Input :=
  ⟨p.method,text p.subject,target,.primitive p.extra⟩

def observe (a : Input) (h : World) (x : Observation) :=
  decide (a.actuals.length = x.length ∧ a.actuals = x.values.map Objects.Value.primitive) &&
    x.count.all (fun n => decide (h.extra.count "call" = n))

def agrees (p : Program) (h : World) :=
  match p.body with
  | .record x => observe p.input (save h target p.input.actuals) x
  | _ => true

def callable (_ : World) (f : Objects.Value) := decide (f = closure)

def call (mode : Body) (h : World) (f this : Objects.Value) (vs : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if f = closure then
    match mode with
    | .record _ => some (.normal sentinel,save h this vs)
    | .throwing => some (StringScripts.raiseError h)
    | .getter => none
  else none

def methods (b : Body) : Strings.Ops State :=
  {StringScripts.operations with
    conversion.callable := callable, conversion.call := call b}

def ops (b : Body) : Strings.Protocol.Ops State :=
  ⟨methods b,StringEdition.symbol,fun _ _ _ => none⟩

def error (h : World) : Strings.Protocol.Result State :=
  (.throwValue (.object h.nodes.length),(h.allocate (StringScripts.proto 6)).2)

theorem fresh_error (h : World) :
    StringScripts.raiseError h =
      (.throwValue (.object h.nodes.length),(h.allocate (StringScripts.proto 6)).2) ∧
    h.node h.nodes.length = none ∧
    (error h).2.node h.nodes.length = some (StringScripts.proto 6) :=
  ⟨rfl,h.allocate_fresh (StringScripts.proto 6),h.node_allocate _⟩

theorem small (a : Input) : a.actuals.length ≤ Arrays.maxLength := by
  cases a with
  | mk m receiver pattern extra => cases m <;> first | exact (by decide : 1 ≤ Arrays.maxLength) | exact (by decide : 2 ≤ Arrays.maxLength)

theorem observed (ok : observe a (save h this a.actuals) x = true) :
    Captured h this a.actuals (save h this a.actuals) ∧
    a.actuals.length = x.length ∧ a.actuals = x.values.map Objects.Value.primitive ∧
    ∀ n, x.count = some n → (save h this a.actuals).extra.count "call" = n := by
  obtain ⟨data,count⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨size,vals⟩ := of_decide_eq_true data
  refine ⟨captured h this (small a),size,vals,?_⟩
  intro n eq
  rw [eq] at count
  exact of_decide_eq_true count

end JsProof.Test262.StringHook
