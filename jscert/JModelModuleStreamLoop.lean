import FlowLinear
import Test262DynamicStreams

/-!
Array iteration starts after all imports have been issued. Consume one
adapter result per turn, preserving the accumulated output and reporting
the actual unconsumed suffix on the first rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamLoop
open Test262 Test262.DynamicStreams
open Flow.Linear (machine Code effect fetch)
open Flow (Runs)
open Values (Datum)
variable {x : Results} {early : Nat → Bool} {acc last : List Datum}
  {items : List Source} {out : Exit}

def iterate (x : Results) (early : Nat → Bool) : List Source → Code (List Datum) Exit
  | [] => .read fun acc => .done ⟨acc,ModuleDynamic.returned,[],false⟩
  | input :: rest =>
    .read fun acc =>
      fetch (pull acc.length (input.loaded x) (early acc.length)) fun r =>
        match r.reply with
        | .fulfilled v =>
          fetch (field x v) fun d => .write (acc ++ [d]) (iterate x early rest)
        | .rejected e => .done ⟨acc,.rejected e,rest,r.closing⟩

theorem iterate_eq : effect (iterate x early items) acc =
    (consume x early acc items).map (fun r => (r,r.output)) := by
  induction items generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    rw [iterate,effect,Flow.Linear.lookup,consume]
    cases pull acc.length (a.loaded x) (early acc.length) with
    | none => rfl
    | some r =>
      rw [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_bind,Option.bind_some]
      cases r.reply with
      | rejected => rfl
      | fulfilled v =>
        dsimp only
        rw [Flow.Linear.lookup]
        cases field x v with
        | none => rfl
        | some d => exact ih (acc := acc ++ [d])

theorem iterate_iff : Runs machine (iterate x early items) acc out last ↔
    consume x early acc items = some out ∧ out.output = last := by
  rw [Flow.Linear.runs_iff,iterate_eq]
  cases consume x early acc items with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some result =>
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,
      fun ⟨eq,h⟩ => by cases eq; cases h; rfl⟩

theorem stops_at (x : Results) (early : Nat → Bool) (acc : List Datum)
    (prefixItems : List Bool) (rest : List Source) :
    let saved := acc ++ prefixItems.map (pick x)
    Runs machine (iterate x early (prefixItems.map entry ++ .bad :: rest)) acc
      ⟨saved,.rejected x.error,rest,true⟩ saved :=
  iterate_iff.mpr ⟨stops _ _ _ _ _,rfl⟩

def Reported (p : DynamicStreams.Program) (early : Nat → Bool) (n : Notice) :=
  ∃ r reply, Runs machine (iterate p.values early eager) [] r r.output ∧
    Runs machine (.action (fun a => (rejectionHandler p.values p.unexpected {r with output := a}).map
      (fun value => (value,a))) "unexpected import rejection") r.output reply r.output ∧
    finish false reply = some n

theorem reported_iff {p n} : Reported p early n ↔ loopClient p early = some n := by
  rw [loopClient]
  constructor
  · rintro ⟨r,reply,loop,handled,done⟩
    rw [Runs.action_iff] at handled
    have h : rejectionHandler p.values p.unexpected r = some reply := by
      change (rejectionHandler p.values p.unexpected r).map _ = _ at handled
      cases e : rejectionHandler p.values p.unexpected r <;> rw [e] at handled
      · contradiction
      · cases handled; rfl
    exact Objects.Assign.bind_some_iff.mpr ⟨_,(iterate_iff.mp loop).1,
      Objects.Assign.bind_some_iff.mpr ⟨_,h,done⟩⟩
  · intro h
    obtain ⟨r,loop,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨reply,handled,done⟩ := Objects.Assign.bind_some_iff.mp h
    refine ⟨r,reply,iterate_iff.mpr ⟨loop,rfl⟩,Runs.action_iff.mpr ?_,done⟩
    change (rejectionHandler p.values p.unexpected r).map _ = _
    rw [handled]
    rfl

end JsProof.JSCert.Registered.StreamLoop
