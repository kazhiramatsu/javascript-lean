import FlowKeyedAdderInput

/-!
The log and captured receiver table survive an expected throw. Save
those observables before checking the result, and reject a poisoned
callback regardless of the result seen by the script.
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


def confirm (i : ObjectId) (out : End Engine) (name : Option String)
    (raises : Option ErrorName) : Plan Unit :=
  insist (decide (out.heap.extra.poison = false)) <|
    match raises with
    | some e => .read fun s => insist (name.isNone && matchesError s out e) (.done ())
    | none => insist (decide (out.result = .normal (.object i))) <|
      match name with
      | some x => bindName x (.object i)
      | none => .done ()

theorem confirm_eq (i : ObjectId) (out : End Engine) (name : Option String)
    (raises : Option ErrorName) (s : KeyedAdder.State) :
    store (confirm i out name raises) s = accept s i out name raises := by
  unfold confirm accept
  rw [store_test]
  apply continue_eq;intro _
  cases raises with
  | some =>
    dsimp only
    rw [store_read,store_test];rfl
  | none =>
    dsimp only
    rw [store_test]
    apply continue_eq;intro _
    cases name with
    | some x => exact bind_eq ..
    | none => rfl

def publish (s : KeyedAdder.State) (t : KeyedTable.State) (b : Brand) (name : Option String)
    (raises : Option ErrorName) (i : ObjectId) (out : End Engine) : Plan Unit :=
  .write (save s t b i out) (confirm i out name raises)

theorem publish_eq (s : KeyedAdder.State) (t : KeyedTable.State) (b : Brand)
    (name : Option String) (raises : Option ErrorName) (i : ObjectId) (out : End Engine)
    (u : KeyedAdder.State) :
    store (publish s t b name raises i out) u = accept (save s t b i out) i out name raises := by
  rw [publish,store_write,confirm_eq]

theorem thrown {d : KeyedTable.State} {i : ObjectId} {e : ErrorName}
    (ran : Trace (publish s d b name (some e) i out) s () t) :
    name = none ∧ matchesError (save s d b i out) out e = true ∧ t = save s d b i out := by
  rw [Trace,store_trace,publish_eq] at ran
  exact matched ran

def construct (fuel : Nat) (b : Brand) (src : Feed) (name : Option String)
    (raises : Option ErrorName) : Plan Unit :=
  .read fun s =>
  ask (argument s src) fun (arg,t) =>
  KeyedConstruction.launch (request s t b arg) (budget arg + fuel) (publish s t b name raises)

theorem construct_eq (b : Brand) (src : Feed) (name : Option String) (raises : Option ErrorName)
    (s : KeyedAdder.State) :
    store (construct 0 b src name raises) s = KeyedAdder.construct s b src name raises := by
  rw [construct,store_read,ask_store,argument_eq,KeyedAdder.construct]
  apply continue_eq;rintro ⟨arg,t⟩
  rw [KeyedConstruction.launch_eq _ arg.args]
  dsimp only [request]
  apply continue_eq;rintro ⟨i,w⟩
  apply continue_eq;intro r;exact publish_eq ..

theorem construct_iff : Trace (construct fuel b src name raises) s () t ↔
    ∃ arg u, input s src = some (arg,u) ∧
      Trace (KeyedConstruction.launch (request s u b arg) (budget arg + fuel)
        (publish s u b name raises)) s () t := by
  rw [Trace,store_trace,construct,store_read,ask_store,argument_eq]
  constructor
  · intro ok
    obtain ⟨⟨arg,u⟩,got,last⟩ := unpack ok
    exact ⟨_,_,got,store_trace.mpr last⟩
  · rintro ⟨_,_,got,last⟩
    exact repack got (store_trace.mp last)

theorem construct_sound (ran : Trace (construct fuel b src name raises) s () t) :
    Constructed s b src name raises t := by
  obtain ⟨arg,u,got,ran⟩ := construct_iff.mp ran
  obtain ⟨_,_,_,made,body,last⟩ := KeyedConstruction.launch_sound ran
  rw [Trace,store_trace,publish_eq] at last
  exact ⟨_,_,_,_,_,got,made,body,last⟩

theorem construct_complete (ok : Constructed s b src name raises t) :
    Enough fun n => Trace (construct n b src name raises) s () t := by
  obtain ⟨arg,u,i,w,r,got,made,ran,last⟩ := ok
  have done : Trace (publish s u b name raises i r) s () t := by
    rw [Trace,store_trace,publish_eq];exact last
  have stage := KeyedConstruction.launch_complete (r := request s u b arg)
    (next := publish s u b name raises) made ran done (budget arg)
  exact stage.map fun _ body => construct_iff.mpr ⟨_,_,got,body⟩

end JsProof.Test262.KeyedAdderComposition
