import FlowClassRegExpFlagsAccess
import FlowClassConfirm
import FlowClassLinearFallback
import FlowClassLinearScope
import Test262RegexpFlags

/-! Snapshot the prototype descriptor and fetch the getter identity.
    User getters may append text to the log or allocate and throw an
    error object. Both branches update the current world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

abbrev V := Objects.Value
abbrev Act := Flow.Linear.Code World

def issue (o : Object) : Act ObjectId := emit fun h => h.allocate o

def act : Action → Act (Objects.Completion V)
  | .log units => emit fun h =>
    (.normal .undef,{h with extra.emitted := h.extra.emitted ++ units})
  | .fail => (issue (StringScripts.proto 6)).bind fun i => .done (.throwValue (.object i))

theorem act_effect (a h) : eval (act a) h = some (effect h a) := by cases a <;> rfl

def handler : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun fn v _ => .read fun h =>
  match StringFlags.builtin fn with
  | some f => .done (RegExpFlags.has prototype (StringFlags.original h.extra.scope) f v)
  | none =>
    match h.extra.hooks.find? (fun p => p.1 == fn) with
    | some (_,action) => act action
    | none => .done .typeError

theorem handles : Flow.OrdinaryAccess.Dispatches machine handler getter := by
  intro fn v args h result t
  rw [Flow.Linear.runs_iff,handler,eval]
  dsimp only [getter]
  cases StringFlags.builtin fn with
  | some f => rfl
  | none =>
    cases h.extra.hooks.find? (fun p => p.1 == fn) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨_,a⟩
      dsimp only
      rw [act_effect]

def describe : Act ObjectId := .read fun h =>
  fetch (h.node prototype) fun o =>
    fetch (o.own Strings.Protocol.flags) fun d => issue (DescriptorScripts.attributes d)

theorem describe_effect (h) : eval describe h = snapshot h := by
  rw [describe,eval,snapshot]
  apply Reads.visit
  intro o
  apply Reads.visit
  intro d
  rfl

def save : Act Unit :=
  describe.bind fun i =>
    (Flow.OrdinaryAccess.get handler i (key "get") (.object i) 2).bind fun
    | .normal (.object fn) => insist (decide (fn = accessor)) <| .read fun h =>
      .write {h with extra.captured := some fn} (.done ())
    | _ => .blocked "flags getter not found"

theorem save_effect (h) : eval save h = (capture h).map receipt := by
  rw [save,capture]
  apply Flow.Linear.Gate.value (describe_effect h)
  intro i u
  apply Flow.Linear.Gate.value (effect_of_implements (get_iff handles i (key "get") (.object i) 2) u)
  intro out v
  rcases out with (_|fn|_)|_|_ <;> try rfl
  dsimp only
  by_cases ok : fn = accessor
  · rw [decide_eq_true ok,ite_eq_left ok]
    rfl
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

theorem capture_iff {h t} : capture h = some t ↔ Captured h t := by
  refine ⟨captured,?_⟩
  rintro ⟨i,u,v,⟨o,d,node,own,eq,_⟩,read,rfl⟩
  rw [capture,snapshot,node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [own]
  dsimp only [Option.bind_some]
  rw [eq]
  dsimp only [pure,Pure.pure,Option.bind_some]
  rw [Objects.get_iff.mp read]
  dsimp only [Option.bind_some]
  rw [ite_eq_left rfl]

end JsProof.Test262.RegexpFlags.AggregateFlow
