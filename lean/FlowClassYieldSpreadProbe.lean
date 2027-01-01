import FlowClassYieldSpreadTerm

/-! Checks are effects on the current generator state. Both dense reads
    happen before the element-wise comparison. A private name is tested
    as an ordinary own key independently of the private slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def probe (p : Probe) : Code State Event :=
  .read fun s => match s.binding.path with
    | .hidden hidden =>
      fetch (hidden.target p) fun i =>
      fetch (s.data.heap.node i) fun o =>
      insist (o.own (.string p.key)).isNone (.done (.absent i p.key))
    | _ => .blocked "expected private generator"

theorem probe_effect (p s) :
    effect (probe p) s = (Probe.check s p).map fun e => (e,s) := by
  rw [probe,effect,Probe.check,Binding.probe]
  cases s.binding.path with
  | hidden hidden =>
    dsimp only
    cases hidden.target p with
    | none => rfl
    | some i =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases s.data.heap.node i with
      | none => rfl
      | some o =>
        dsimp only [Option.bind_some]
        cases (o.own (.string p.key)).isNone <;> rfl
  | _ => rfl

def pair (i j : ObjectId) : Code State Event :=
  .read fun s =>
  (isolate s.data (dense i)).bind fun x =>
  (isolate s.data (dense j)).bind fun y =>
    insist (compareArray x.1 y.1) (.done (.compareArray i j x.1))

theorem pair_effect (i j s) :
    effect (pair i j) s = (do
      let xs ← s.data.dense i
      let ys ← s.data.dense j
      guard (compareArray xs ys)
      return (Event.compareArray i j xs,s)) := by
  rw [pair,effect,sequence,isolate_eq,dense_effect]
  cases s.data.dense i with
  | none => rfl
  | some xs =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,isolate_eq,dense_effect]
    cases s.data.dense j with
    | none => rfl
    | some ys =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      cases compareArray xs ys <;> rfl

def verify : Test → Code State Event
  | .same e a b => (term a).bind fun x => (term b).bind fun y =>
    insist (Test262.Properties.same x y == e) (.done (.same e x y))
  | .isArray a => (term a).bind fun
    | .object i => .read fun s => insist (s.data.arrays.contains i) (.done (.isArray i))
    | _ => .blocked "expected array"
  | .compareArray a b => (term a).bind fun
    | .object i => (term b).bind fun
      | .object j => pair i j
      | _ => .blocked "expected second array"
    | _ => .blocked "expected first array"
  | .absent p => probe p

theorem verify_effect (t s) :
    effect (verify t) s = (Test.check s t).map fun e => (e,s) := by
  cases t with
  | absent p => exact probe_effect p s
  | same e a b =>
    rw [verify,sequence,term_effect,Test.check]
    cases Term.eval s a with
    | none => rfl
    | some x =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,term_effect]
      cases Term.eval s b with
      | none => rfl
      | some y =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        cases (Test262.Properties.same x y == e) <;> rfl
  | isArray a =>
    rw [verify,sequence,term_effect,Test.check]
    cases Term.eval s a with
    | none => rfl
    | some x =>
      cases x with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
        cases s.data.arrays.contains i <;> rfl
      | _ => rfl
  | compareArray a b =>
    rw [verify,sequence,term_effect,Test.check]
    cases Term.eval s a with
    | none => rfl
    | some x =>
      cases x with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        rw [sequence,term_effect]
        cases Term.eval s b with
        | none => rfl
        | some y =>
          cases y with
          | object j =>
            dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
            rw [pair_effect]
            cases s.data.dense i with
            | none => rfl
            | some xs =>
              cases s.data.dense j with
              | none => rfl
              | some ys =>
                dsimp only [Option.bind_eq_bind,Option.bind_some]
                cases compareArray xs ys <;> rfl
          | _ => rfl
      | _ => rfl

end JsProof.Test262.YieldSpread.YieldFlow
