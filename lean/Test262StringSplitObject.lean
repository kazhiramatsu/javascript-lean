import ObjectStringSplitOrder
import Test262StringSplit

/-! Closed conversion objects with ordinary data methods. Preserve
the distinction between returning a non-primitive, throwing a string
and throwing a fresh Test262Error. Heap updates of earlier methods are
visible to every later step, including a later throw. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplitOrder
open Objects
open Values (Text Datum Number)
open StringScripts (World State proto)

inductive Body where
  | give (x : Datum)
  | fresh
  | throwText (s : Text)
  | error
  deriving Lean.ToExpr, Repr

abbrev Entries := List (Key × Body)
abbrev Methods := List (ObjectId × Body)

inductive Source where
  | literal (d : Datum)
  | object (fields : Entries)
  deriving Lean.ToExpr, Repr

def fields (i : ObjectId) (h : World) (methods : Methods) :
    Entries → Option (World × Methods)
  | [] => some (h,methods)
  | (k,b) :: rest => do
    let o ← h.node i
    if o.own k = none then
      let (id,t) := h.allocate {}
      fields i (t.setNode i (o.put k (.fresh (.object id)))) ((id,b) :: methods) rest
    else none

inductive Built (i : ObjectId) :
    World → Methods → Entries → World → Methods → Prop where
  | done : Built i h ms [] h ms
  | add {id : ObjectId} {u : World} : h.node i = some o → o.own k = none → h.allocate {} = (id,u) →
      Built i (u.setNode i (o.put k (.fresh (.object id)))) ((id,b) :: ms) rest t next →
      Built i h ms ((k,b) :: rest) t next

theorem built (ok : fields i h ms xs = some (t,next)) : Built i h ms xs t next := by
  induction xs generalizing h ms with
  | nil => cases ok;exact .done
  | cons field xs ih =>
    obtain ⟨k,b⟩ := field
    obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => exact .add hit yes rfl (ih rest)
    next => cases rest

def load (h : World) (ms : Methods) : Source → Option (Objects.Value × World × Methods)
  | .literal d => some (.primitive d,h,ms)
  | .object xs => do
    let (i,u) := h.allocate (proto 0)
    return (.object i,← fields i u ms xs)

inductive Loaded (h : World) (ms : Methods) : Source → Objects.Value → World → Methods → Prop where
  | literal : Loaded h ms (.literal d) (.primitive d) h ms
  | object : h.allocate (proto 0) = (i,u) → h.node i = none →
      Built i u ms xs t next → Loaded h ms (.object xs) (.object i) t next

theorem loaded (ok : load h ms x = some (v,t,next)) : Loaded h ms x v t next := by
  cases x with
  | literal => cases ok;exact .literal
  | object =>
    obtain ⟨⟨u,more⟩,steps,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .object rfl (h.allocate_fresh (proto 0)) (built steps)

def find (ms : Methods) : Objects.Value → Option Body
  | .object i => (ms.find? (fun pair => pair.1 == i)).map Prod.snd
  | _ => none

def invoke (h : World) : Body → Outcome State Objects.Value
  | .give d => (.normal (.primitive d),h)
  | .fresh => (.normal (.object h.nodes.length),(h.allocate (proto 0)).2)
  | .throwText s => (.throwValue (.primitive (.text s)),h)
  | .error => StringScripts.raiseError h

def call (ms : Methods) (h : World) (fn r : Objects.Value) (args : List Objects.Value) :=
  match find ms fn with
  | none => StringCalls.call h fn r args
  | some b => some (invoke h b)

def ops (ms : Methods) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.callable := fun h v => (find ms v).isSome || StringScripts.callable h v
    conversion.call := call ms}

def protocol (ms : Methods) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops ms}

theorem called (hit : find ms fn = some b) (h : World) (r : Objects.Value)
    (args : List Objects.Value) :
    (ops ms).conversion.callable h fn = true ∧
    (ops ms).conversion.call h fn r args = some (invoke h b) := by
  change ((find ms fn).isSome || StringScripts.callable h fn) = true ∧ call ms h fn r args = _
  rw [call,hit]
  exact ⟨rfl,rfl⟩

def uint (n : Number) := StringSplit.modulo (ArraySearch.truncate n)

theorem bound (n : Number) : uint n < 4294967296 := by
  unfold uint
  cases ArraySearch.truncate n with
  | natural | negative => exact Nat.mod_lt _ (by decide)
  | _ => decide

end JsProof.Test262.StringSplitOrder
