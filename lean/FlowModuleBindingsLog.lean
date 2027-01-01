import FlowModuleBindingsValue
import Test262ModuleBindingsArrays

/-!
Prepare a log at an initialized cell. A capture must observe both the
failed name read and typeof, recover the defining array address and
append both entries. A consumer resolves the address again on each read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleBindingsComposition
open ModuleBindings (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleLive (Location)

def allocate (k : Location) : Code Unit :=
  (ModuleLocals.initializeSlot locals k ModuleLive.undef).bind fun _ =>
    record fun s => {s with arrays := (k,[])::s.arrays}

def push (x : String) (a : Location) : Code Unit :=
  (query fun s => s.address a).bind fun owner =>
    (query fun s => s.array a).bind fun xs =>
      insist (decide (xs.length + 2 < 4294967296)) <|
        record fun s => {s with
          arrays := (owner,xs ++ ModuleBindings.pair)::s.arrays
          events := .caught owner x "ReferenceError" "undefined" :: s.events}

def expect (x : Code ModuleLive.Completion) (want : ModuleLive.Completion) : Code Unit :=
  x.bind fun answer => insist (decide (some answer = some want)) (.done ())

def capture (m x a : String) : Code Unit :=
  (expect (value ⟨m,x⟩) (.raised .reference)).bind fun _ =>
    (expect (typeOf ⟨m,x⟩) (.value (ModuleLive.string "undefined"))).bind fun _ =>
      push x ⟨m,a⟩

def read (k : Location) (i : ModuleBindings.Index) (expected : Values.Datum) : Code Unit :=
  (query fun s => s.address k).bind fun owner =>
    (query fun s => s.array k).bind fun xs =>
      fetch (ModuleBindings.select xs i) fun d =>
        insist (Harness.same d expected) <|
          record fun s => {s with checks := s.checks + 1,events := .observed owner i d :: s.events}

theorem allocate_eq (k : Location) (s : World) :
    effect (allocate k) s = (ModuleBindings.allocate s k).map (Prod.mk ()) := by
  rw [allocate,Flow.Linear.sequence,ModuleLocals.initialize_eq,ModuleBindings.allocate]
  change (Option.map _ (ModuleLive.initializeValue s.env k ModuleLive.undef) >>= _) = _
  cases ModuleLive.initializeValue s.env k ModuleLive.undef <;> rfl

theorem expect_eq {x : Code ModuleLive.Completion} {s : World}
    {answer : Option ModuleLive.Completion}
    (eq : effect x s = answer.map (fun v => (v,s))) (want : ModuleLive.Completion)
    (k : Code Unit) :
    effect ((expect x want).bind fun _ => k) s =
      (guard (decide (answer = some want)) >>= fun _ => effect k s) := by
  rw [Flow.Linear.sequence,expect,Flow.Linear.sequence,eq]
  cases answer with
  | none => rfl
  | some v =>
    change (effect (insist (decide (some v = some want)) (.done ())) s >>= _) = _
    cases decide (some v = some want) <;> rfl

theorem capture_eq (m x a : String) (s : World) :
    effect (capture m x a) s = (ModuleBindings.capture s m x a).map (Prod.mk ()) := by
  unfold capture ModuleBindings.capture
  dsimp only
  rw [expect_eq (value_eq _ s)]
  cases decide (ModuleBindings.value s ⟨m,x⟩ = some (.raised .reference)) with
  | false => rfl
  | true =>
    dsimp only [guard,Option.bind_eq_bind,Option.bind]
    rw [expect_eq (typeOf_eq _ s)]
    cases decide (ModuleBindings.typeOf s ⟨m,x⟩ =
        some (.value (ModuleLive.string "undefined"))) with
    | false => rfl
    | true =>
      dsimp only [guard,Option.bind_eq_bind,Option.bind]
      rw [push,after_query]
      cases s.address ⟨m,a⟩ with
      | none => rfl
      | some owner =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [after_query]
        cases s.array ⟨m,a⟩ with
        | none => rfl
        | some xs =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          by_cases short : xs.length + 2 < 4294967296
          · rw [ite_eq_left short,decide_eq_true short]; rfl
          · rw [ite_eq_right short,decide_eq_false short]; rfl

theorem read_eq (k : Location) (i : ModuleBindings.Index) (d : Values.Datum) (s : World) :
    effect (read k i d) s = (ModuleBindings.read s k i d).map (Prod.mk ()) := by
  rw [read,after_query,ModuleBindings.read]
  cases s.address k with
  | none => rfl
  | some owner =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query]
    cases s.array k with
    | none => rfl
    | some xs =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases ModuleBindings.select xs i with
      | none => rfl
      | some got =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind]
        cases Harness.same got d <;> rfl

end JsProof.Test262.ModuleBindingsComposition
