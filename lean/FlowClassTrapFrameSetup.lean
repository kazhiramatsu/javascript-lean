import FlowClassTrapFrameIntro

/-! The handler and proxy are distinct allocations. The registered
    handler must be the value selected by the proxy constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found)
open Flow.Linear.Framed (then_heap)

def start (setup : Setup) (helper : Bool) : Code Unit :=
  insist (setup.trap.wrapped == helper) <|
  (prepare setup.before).bind fun _ =>
  .read fun s => fetch (s.idOf setup.target) fun target =>
  insist ((s.ordinary target).isSome || (s.fn target).isSome) <|
  (fresh {}).bind fun handler =>
  (declare setup.registration (.object handler)).bind fun _ =>
  .read fun t => fetch (t.idOf setup.handler) fun registered =>
  insist (registered == handler) <|
  (fresh {}).bind fun proxy =>
  (declare setup.proxy (.object proxy)).bind fun _ =>
  .read fun u => .write {u with proxy,handler,target} (.done ())

def publish (setup : Setup) (s : StoreState) : World := ⟨setup.trap,s⟩

theorem start_effect (setup helper) :
    effect (start setup helper) {} = ((setup.start helper).map World.store).map receipt := by
  rw [start,Setup.start]
  cases ok : setup.trap.wrapped == helper with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,sequence,prepare_effect]
    cases StoreState.prepare {} setup.before with
    | none => rfl
    | some s =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
      rw [effect]
      cases s.idOf setup.target with
      | none => rfl
      | some id =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases (s.ordinary id).isSome || (s.fn id).isSome with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,sequence,fresh_effect]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [sequence,declare_effect]
          cases (s.fresh {}).2.declare setup.registration (.object (s.fresh {}).1) with
          | none => rfl
          | some t =>
            dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
            rw [effect]
            cases t.idOf setup.handler with
            | none => rfl
            | some hand =>
              dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
              cases hand == (s.fresh {}).1 with
              | false => rfl
              | true =>
                rw [insist,ite_eq_left rfl,sequence,fresh_effect]
                dsimp only [Option.bind_eq_bind,Option.bind_some]
                rw [sequence,declare_effect]
                cases (t.fresh {}).2.declare setup.proxy (.object (t.fresh {}).1) <;> rfl

theorem active_eq {setup : Setup} {helper w} (ok : setup.start helper = some w) :
    w.active = setup.trap := by
  rw [Setup.start] at ok
  repeat obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  rfl

theorem start_iff {setup helper s} :
    Flow.Runs machine (start setup helper) {} () s ↔ setup.start helper = some (publish setup s) := by
  rw [Flow.Linear.Commands.exact_run (start_effect setup helper)]
  cases eq : setup.start helper with
  | none => constructor <;> intro no <;> cases no
  | some w =>
    obtain ⟨a,t⟩ := w
    have same : a = setup.trap := active_eq eq
    subst a
    constructor <;> intro yes <;> cases yes <;> rfl

end JsProof.Test262.ProxyCall.TrapFlow
