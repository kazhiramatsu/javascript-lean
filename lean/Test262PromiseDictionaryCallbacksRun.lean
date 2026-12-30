import Test262PromiseDictionaryCallbacksCalls

/-!
The observed schedule must be silent until the loop sentinel is removed. Run the result callback on the allocated object between the two counter increments. A failed assertion in that body cannot produce the final callback count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryCallbacks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open PromiseDictionaryLedger (Event Signal Played State begin run)

def prior (p : Program) : Bool :=
  match p.body with
  | .inline _ (some wanted) => Properties.same (num 0) (num wanted)
  | _ => true

def forwarded (s : Plan) : Body → Bool
  | .inline .. => s.calls.isEmpty
  | .delegated expected =>
    decide (s.calls = [num expected.first,num expected.second]) &&
      Properties.same (num s.calls.length) (num expected.count)

def silent : List Event → List Signal
  | [] => []
  | _::tail => .silent::silent tail

def signals (s : Plan) (id : ObjectId) : List Signal :=
  silent s.events ++ [.resolve id]

def context (p : Program) (t : State) (id : ObjectId) : PromiseDictionary.Check.Context :=
  {heap:=t.heap,env:=p.env,result:=id}

abbrev Counts := Nat × Nat

def onResult (p : Program) (ctx : PromiseDictionary.Check.Context) (c : Counts) : Option Counts := do
  let entered := c.1+1
  guard (PromiseDictionary.Check.passes ctx none p.tests)
  return (entered,c.2+1)

def check (p : Program) (s : Plan) (rs : List Signal) (t : State) : Bool :=
  match rs.getLast? with
  | some (.resolve id) =>
    prior p && forwarded s p.body && decide (rs = signals s id) &&
    decide (onResult p (context p t id) (0,0) = some ⟨p.started,p.ended⟩)
  | _ => false

def verify (p : Program) : Bool :=
  (prepare p).any fun s =>
    (run p.op (begin s.heap) (s.events ++ [.close])).any (fun pair => check p s pair.1 pair.2)

structure Acceptance (p : Program) (s : Plan) (id : ObjectId) (t : State) : Prop where
  before : prior p = true
  ready : prepare p = some s
  arguments : forwarded s p.body = true
  jobs : Played p.op (begin s.heap) (s.events ++ [.close]) (signals s id) t
  counter : t.Valid
  order : t.keys = PromiseDictionaryLedger.additions (s.events ++ [.close])
  ended : t.scanning = false ∧ PromiseDictionaryLedger.holes t.entries = 0
  created : ∃ o, t.heap.node id = some o ∧ o.prototype = none ∧ o.extensible = true ∧
    o.creationOrder = t.keys ∧
    ∀ {k v}, (⟨k,some v⟩ : PromiseDictionaryLedger.Entry) ∈ t.entries →
      o.own k = some (.data v true true true)
  checks : PromiseDictionary.Check.Checked (context p t id) none p.tests
  calls : p.started = 1 ∧ p.ended = 1

def Passed (p : Program) : Prop := ∃ s id t, Acceptance p s id t

theorem callback {p : Program} {ctx : PromiseDictionary.Check.Context}
    (ok : onResult p ctx (0,0) = some ⟨p.started,p.ended⟩) :
    PromiseDictionary.Check.Checked ctx none p.tests ∧ p.started = 1 ∧ p.ended = 1 := by
  unfold onResult at ok
  obtain ⟨_,valid,eq⟩ := Async.bind_some ok
  have both : ((1,1) : Counts) = ⟨p.started,p.ended⟩ := Option.some.inj eq
  exact ⟨PromiseDictionary.Check.checked (guarded valid),
    (congrArg Prod.fst both).symm,(congrArg Prod.snd both).symm⟩

theorem lastStep {op : Variant} {events : List Event} {s t : State} {id : ObjectId}
    (ok : s.Valid)
    (ran : Played op s (events ++ [.close])
      (silent events ++ [.resolve id]) t) :
    ∃ u, u.Valid ∧ PromiseDictionaryLedger.Step op u .close (.resolve id) t := by
  induction events generalizing s with
  | nil =>
    cases ran with
    | next action rest =>
      cases rest
      exact ⟨_,ok,action⟩
  | cons x xs ih =>
    rw [silent,List.cons_append,List.cons_append] at ran
    cases ran with
    | next action rest => exact ih (action.valid ok) rest

end JsProof.Test262.PromiseDictionaryCallbacks
