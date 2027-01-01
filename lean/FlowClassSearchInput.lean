import FlowClassSearchTerm

/-! Create arrays and records after evaluating every source element.
    Evaluate the explicit receiver before any of the search arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

def record (o : Object) : List (Key × Term) → Code V
  | [] => emit (fun h => fresh h o)
  | (k,a)::rest => (term a).bind fun v => record (o.put k (.fresh v)) rest

theorem record_effect (o entries h) : effect (record o entries) h = fields h o entries := by
  induction entries generalizing h o with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨k,a⟩ := pair
    rw [record,fields]
    apply receiving (term_effect a h)
    intro _ _
    exact ih _ _

def input : Input → Code V
  | .basic t => term t
  | .array xs => (Flow.Events.compile slot xs).bind literalArray
  | .record entries => record plain entries
  | .construct _ terms =>
    (Flow.Events.compile term terms).bind fun vs =>
      fetch (Arrays.construct (some ArrayScripts.arrayProto) vs) allocate
  | .read base k =>
    (term base).bind fun
    | .object i => .read fun t => fetch (k.eval t) (value i)
    | _ => .blocked "property base is not an object"

theorem input_effect (a h) : effect (input a) h = a.eval h := by
  cases a with
  | basic b => exact term_effect b h
  | array xs =>
    rw [input,Input.eval]
    apply receiving (slots_effect xs h)
    exact literal_effect
  | record entries => exact record_effect plain entries h
  | construct _ ts =>
    rw [input,Input.eval]
    apply receiving (list_effect term_effect ts h)
    intro vs t
    apply Reads.visit
    intro _
    rfl
  | read b k =>
    rw [input,Input.eval]
    apply receiving (term_effect b h)
    intro v t
    cases v with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro _
      exact value_effect ..
    | _ => rfl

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
      insist (ArrayScripts.isArray ready i) <|
      (receiver c i).bind fun self =>
      (Flow.Events.compile input c.args).bind fun args =>
        .done (arguments c.method self args)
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

end JsProof.Test262.SearchScripts.SearchFlow
