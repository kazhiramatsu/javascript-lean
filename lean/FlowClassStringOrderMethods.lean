import FlowClassStringOrderFields
import FlowClassStringSplitLookup

/-! Conversions dispatch through the installed closures. Missing
    closures delegate to the shared conversion and array-join table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

def source (ms : Methods) : Source → Code (V × Methods)
  | .literal d => .done (.primitive d,ms)
  | .object xs => literal ms xs (proto 0)

theorem source_iff {ms x h v t next} :
    Runs machine (source ms x) h (v,next) t ↔ Loaded h ms x v t next := by
  cases x with
  | literal d =>
    constructor
    · intro seen; cases seen; exact .literal
    intro ok; cases ok; exact .done
  | object xs =>
    rw [source,literal_iff]
    constructor
    · rintro ⟨i,s,made,rfl,ok⟩
      have fresh := h.allocate_fresh (proto 0)
      rw [made] at fresh
      exact .object made fresh ok
    intro seen
    cases seen with
    | object made _ more => exact ⟨_,_,made,rfl,more⟩

def body : Body → OutcomeCode V
  | .give d => .done (.normal (.primitive d))
  | .fresh => (allocate (proto 0)).bind fun i => .done (.normal (.object i))
  | .throwText s => .done (.throwValue (.primitive (.text s)))
  | .error => StringScripts.StringFlow.raise

theorem body_effect (b h) : effect (body b) h = some (invoke h b) := by
  cases b <;> rfl

def dispatch (ms : Methods) (fn recv : V) : OutcomeCode V :=
  match find ms fn with
  | some b => body b
  | none => StringCalls.ArgumentFlow.applyMethod fn recv

theorem dispatch_effect (ms fn recv args h) :
    effect (dispatch ms fn recv) h = call ms h fn recv args := by
  rw [dispatch,call]
  cases find ms fn with
  | none => exact StringCalls.ArgumentFlow.apply_effect fn recv args h
  | some b => exact body_effect b h

def methods (ms : Methods) : Flow.Coercion.Methods State Empty Empty :=
  { StringCalls.ArgumentFlow.methods with
    callable := fun h v => (find ms v).isSome || StringScripts.callable h v
    call := fun fn recv _ => dispatch ms fn recv }

theorem models (ms) : Flow.Coercion.Models machine (methods ms) (ops ms).conversion := by
  refine ⟨StringCalls.ArgumentFlow.models.get,fun _ _ => rfl,?_⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,methods]
  exact (dispatch_effect ms fn recv args h) ▸ Iff.rfl

def strings (ms : Methods) : Flow.StringPlan.Methods State :=
  ⟨methods ms,StringScripts.StringFlow.plain.regexp⟩

theorem string_models (ms) : Flow.StringPlan.Models (strings ms) (ops ms) :=
  ⟨models ms,StringScripts.StringFlow.plain_models.probe⟩

def table (ms : Methods) : Flow.StringProtocol.Methods State :=
  ⟨strings ms,StringSplit.SplitFlow.primitive⟩

theorem table_models (ms) : Flow.StringProtocol.Models (table ms) (protocol ms) :=
  ⟨string_models ms,StringSplit.SplitFlow.models.primitive⟩

end JsProof.Test262.StringSplitOrder.OrderFlow
