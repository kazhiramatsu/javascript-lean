import FlowClassSearchEffectsRealm
import Test262SearchEffectsExec

/-! Construct closure-bearing arguments in source order. Every entry in
    the argument list executes before building the search request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def record (o : Object) : List (Key × Item) → Code V
  | [] => emit fun h => let (i,t) := h.allocate o; (.object i,t)
  | (k,a)::rest => (item a).bind fun v => record (o.put k (.fresh v)) rest

theorem record_effect (o entries h) : effect (record o entries) h = fields h o entries := by
  induction entries generalizing h o with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨k,a⟩ := pair
    rw [record,fields]
    apply receiving (item_effect a h)
    intro _ _
    exact ih _ _

theorem list_effect {A : Type} {step : A → Code V} {ev : Realm → A → Option (V × Realm)}
    (one : ∀ a h, effect (step a) h = ev h a) (items h) :
    effect (Flow.Events.compile step items) h = evalList ev h items :=
  Flow.Linear.Gate.collected one (fun _ => rfl) (fun _ _ _ => rfl) items h

def input : Input → Code V
  | .basic b => base.embed (SearchScripts.SearchFlow.input b)
  | .item a => item a
  | .record entries => record SearchScripts.plain entries
  | .construct items => (Flow.Events.compile item items).bind fun vs =>
      fetch (Arrays.construct (some ArrayScripts.arrayProto) vs) fun o =>
        base.embed (SearchScripts.SearchFlow.allocate o)

theorem input_effect (a h) : effect (input a) h = a.eval h := by
  cases a with
  | basic b => exact shared (SearchScripts.SearchFlow.input_effect b (project h))
  | item b => exact item_effect b h
  | record entries => exact record_effect SearchScripts.plain entries h
  | construct ts =>
    rw [input,Input.eval]
    apply receiving (list_effect item_effect ts h)
    intro vs t
    apply Reads.visit
    intro o
    exact shared (h := t) (p := SearchScripts.SearchFlow.allocate o) rfl

def receiver (c : Call) (i : ObjectId) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some a => input a

theorem receiver_effect (c i h) : effect (receiver c i) h = c.receiver i h := by
  unfold receiver Call.receiver
  cases c.explicit with
  | none => rfl
  | some a => exact input_effect a h

def request (c : Call) : Code Request :=
  (input c.holder).bind fun
  | .object i => .read fun ready =>
      insist (ArrayScripts.isArray (project ready) i) <|
      (receiver c i).bind fun self =>
      (Flow.Events.compile input c.args).bind fun args =>
        .done (SearchScripts.arguments c.method self args)
  | _ => .blocked "missing method holder"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,Call.request]
  apply receiving (input_effect c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    rw [effect]
    apply allowed
    intro _
    apply receiving (receiver_effect c i ready)
    intro _ t
    apply receiving (list_effect input_effect c.args t)
    intros
    rfl
  | _ => rfl

end JsProof.Test262.SearchEffects.HookFlow
