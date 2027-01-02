import FlowKeyedAdderPair

/-!
Only constructor calls use the additional budget. Method installation,
captures and all wrapper observations run at their original positions in
the same persistent script state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedAdderComposition
open Values Objects Flow.Linear KeyedAdder
open GeneratorMeta (V key num repack unpack)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName methodKey)
open KeyedTableComposition (expect expect_eq atom atom_eq)
open KeyedConstruction (ask_store)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedAdder.State} {x : String} {b : Brand} {src : Feed}
  {name : Option String} {raises : Option ErrorName} {out : End Engine} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedAdder.Program} {strict helpers : Bool}


def command (fuel : Nat) : Cmd → Plan Unit
  | .user => .read fun s => insist (!s.user) <| .write {s with user := true} (.done ())
  | .variable x v => declare x v
  | .capture items => materialize items
  | .remember x b => saveMethod x b
  | .counter => .read fun s =>
    insist s.logs.counter.isNone <|
      .write {s with logs := {s.logs with counter := some 0}} (.done ())
  | .buffer x => .read fun s =>
    insist (!s.logs.buffers.contains x) <|
      .write {s with logs := {s.logs with buffers := x::s.logs.buffers}} (.done ())
  | .change b mod => patch b mod
  | .construct b src name raises => construct fuel b src name raises
  | .same c x => compare c x
  | .pair i j => comparePair i j
  | .list items => compareList items
  | .belongs x b => .read fun s =>
    ask (KeyedTableComposition.instancePlan s.env x b) fun ok => insist ok (.done ())

theorem command_eq (cmd : Cmd) (s : KeyedAdder.State) :
    store (command 0 cmd) s = run s cmd := by
  cases cmd with
  | user => rw [command,store_read,store_test,run,user];rfl
  | «variable» => exact declare_eq ..
  | capture => exact capture_eq ..
  | remember => exact remember_eq ..
  | counter => rw [command,store_read,store_test,run,counter];rfl
  | buffer => rw [command,store_read,store_test,run,buffer];rfl
  | change => exact patch_eq ..
  | construct => exact construct_eq ..
  | same => exact compare_eq ..
  | pair => exact pair_eq ..
  | list => exact list_eq ..
  | belongs =>
    rw [command,store_read,ask_store,KeyedTableComposition.instance_eq,run]
    apply continue_eq;intro ok;rw [store_test];rfl

theorem command_sound (ran : Trace (command fuel cmd) s () t) : Step s t cmd := by
  cases cmd with
  | construct => exact construct_sound ran
  | _ => exact step_sound (by rw [← command_eq];exact store_trace.mp ran)

theorem independent (ok : run s cmd = some t) (stable : ∀ f, command f cmd = command 0 cmd) :
    Enough fun f => Trace (command f cmd) s () t :=
  ⟨0,fun f _ => store_trace.mpr (by rw [stable f,command_eq];exact ok)⟩

theorem command_complete (ok : Step s t cmd) :
    Enough fun f => Trace (command f cmd) s () t := by
  cases cmd with
  | construct => exact construct_complete ok
  | same => exact Enough.pure (same_iff.mpr ok)
  | pair => exact Enough.pure (pair_iff.mpr ok)
  | list => exact Enough.pure (list_iff.mpr ok)
  | «variable» =>
    obtain ⟨v,u,got,bound⟩ := ok
    exact independent (repack got bound) (fun _ => rfl)
  | belongs =>
    obtain ⟨hit,rfl⟩ := ok
    apply independent _ (fun _ => rfl)
    exact repack (KeyedTable.belongs_iff.mpr hit) (repack (x := ()) rfl rfl)
  | _ => exact independent ok (fun _ => rfl)

end JsProof.Test262.KeyedAdderComposition
