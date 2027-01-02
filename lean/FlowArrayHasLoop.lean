import FlowArrayHasTrap

/-! A missing own property delegates to the exotic parent. A false
answer is possible exactly when the expected handler was called,
the target missed, and the recorded key is present in the log. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}
open Flow.Linear (insist continue_eq lookup_eq)
open Flow.ProxyPresence (dispatch dispatch_iff)

def inquire (i : ObjectId) (k : Key) : Code Memory (Objects.Completion Bool) :=
  insist (decide (i = source)) <| .read fun s =>
    fetch (s.node i) fun o =>
      if (o.own k).isSome then .done (.normal true) else
        insist (decide (o.prototype = some proxyId)) <|
          dispatch hooks methods proxyId k

theorem inquire_effect (i : ObjectId) (k : Key) (s : Memory) :
    effect (inquire i k) s = has s i k := by
  rw [inquire,Flow.Linear.test,has]
  apply continue_eq
  intro _
  rw [effect]
  apply lookup_eq
  intro o
  cases (o.own k).isSome with
  | true => rfl
  | false =>
    rw [ite_eq_right (Bool.false_ne_true),Flow.Linear.test]
    exact continue_eq fun _ =>
      Flow.Linear.effect_of_implements (dispatch_iff trap_models proxyId k) s

theorem absent_iff :
    Flow.Runs machine (inquire source k) h (.normal false) t ↔ Asked h k t := by
  rw [Flow.Linear.runs_iff,inquire_effect]
  constructor
  · exact fun r => (asked r).2
  · rintro ⟨⟨o,node,missing,parent⟩,_,executed,_⟩
    rw [has]
    change (h.node source >>= _) = _
    rw [node,Option.bind_eq_bind,Option.bind_some]
    rw [missing,parent]
    exact Objects.Proxies.Presence.run_iff.mpr executed

def walk : List Nat → Code Memory Unit
  | [] => .done ()
  | i::is => (inquire source (indexKey i)).bind fun
    | .normal false => walk is
    | _ => .blocked "a search miss was required"

theorem walk_iff {ks : List Nat} :
    Flow.Runs machine (walk ks) h () t ↔ ArrayHas.Trace h ks t := by
  induction ks generalizing h with
  | nil =>
    rw [walk]
    exact ⟨fun run => by cases run; exact .nil,fun path => by cases path; exact .done⟩
  | cons i ks ih =>
    rw [walk,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨status,u,first,more⟩
      cases status with
      | normal answer =>
        cases answer with
        | false => exact .step (absent_iff.mp first) (ih.mp more)
        | true => cases more
      | _ => cases more
    · intro path
      cases path with
      | step first rest =>
        exact ⟨.normal false,_,absent_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ArrayHasComposition
