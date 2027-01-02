import FlowTypedDefineAction
import FlowSeries

/-! Independent local helper checks execute in order. Successful
prefixes have unique frame states regardless of later mutations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}

theorem guarded (b : Bool) (cmd : Code Frame Unit) (h : Frame) :
    store (insist b cmd) h = ((guard b : Option Unit) >>= fun _ => store cmd h) := by
  cases b <;> rfl

theorem action_effect (a : EnvironmentView) (op : Action) (h : Frame) :
    store (action a op) h = step a h op := by
  rw [action,Flow.Linear.store_read,step]
  apply Flow.Linear.store_lookup
  intro o
  cases op with
  | functions | symbol => rfl
  | put n => exact write_store _ _
  | check n p => exact probe_store _ _ _
  | close | absent | enumerable | firstMissing | emptyLength =>
    rw [perform,guarded];rfl
  | descriptor n =>
    rw [perform,Flow.Linear.store_fetch]
    rfl
  | pair =>
    dsimp only [perform]
    cases h.desc with
    | none => rfl
    | some d =>
      cases d with
      | data => rfl
      | accessor g s _ _ =>
        match g with
        | none | some 0 | some 1 | some (_+3) => rfl
        | some 2 =>
          match s with
          | none | some 0 | some 1 | some 2 | some 3 | some (_+4) => rfl
  | define n attr ok =>
    rw [perform,Flow.Linear.store_bind,contents.embedded,reflect_effect]
    dsimp only [contents]
    cases reflected h.heap (Name.ref a.dynamic n) attr a.big with
    | none => rfl
    | some pair =>
      obtain ⟨status,u⟩ := pair
      cases status with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | flag b =>
            dsimp only [Option.map,Bind.bind,Option.bind]
            rw [Flow.Linear.store_require]
            rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
  | value n =>
    rw [perform,Flow.Linear.store_bind,contents.embedded,read_effect]
    dsimp only [contents]
    cases Objects.get DescriptorScripts.invoke h.heap 1 (Name.ref a.dynamic n) receiver 3 with
    | none => rfl
    | some pair =>
      obtain ⟨status,u⟩ := pair
      cases status with
      | normal v =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [Flow.Linear.store_require]
        rfl
      | _ => rfl

def Actions (a : EnvironmentView) (h : Frame) (xs : List Action) (t : Frame) :=
  Trace (Flow.Series.compile (action a) xs) h () t

theorem actions_iff {xs : List Action} : Actions a h xs t ↔ Steps a h xs t := by
  rw [Actions,Trace,Flow.Linear.store_trace,← steps_iff]
  suffices store (Flow.Series.compile (action a) xs) h = run a h xs by rw [this]
  induction xs generalizing h with
  | nil => rfl
  | cons op xs ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,action_effect,run]
    exact Flow.Linear.continue_eq (fun _ => ih)

theorem append {xs ys : List Action} :
    Actions a h (xs ++ ys) t ↔ ∃ u, Actions a h xs u ∧ Actions a u ys t :=
  Flow.Series.trace_append

end JsProof.Test262.TypedDefineComposition
