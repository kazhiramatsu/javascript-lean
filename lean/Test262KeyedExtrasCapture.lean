import Test262KeyedExtrasOrder

/-!
A dense literal drives a finite for-of loop. Var bindings are created
once. Each iteration overwrites the source variable and constructs a
fresh Map. The uninitialized var declaration leaves the old capture
slot alone. Only the callback writes that slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

def createVar (x : String) :=
  Cmd.bind .mutableVar x (.base (.leaf (.literal .undef)))

def setup (p : Capture) : List Cmd := [createVar p.binding,createVar p.owner,createVar p.slot]

def remember (p : Capture) : KeyedRequest.Request :=
  ⟨p.owner,.computed,.localVar p.binding,.inlineFn (.capture p.slot)⟩

def turn (p : Capture) (k : Datum) : List Cmd :=
  [ .bind .update p.binding (.base (.leaf (.literal k))),
    .bind .update p.owner (.base (.construct (.direct .map) .omit)),
    .effect (.insert (remember p)),
    .same (.base (.leaf (.literal p.expected))) (.base (.leaf (.localVar p.slot))) ]

def loop (p : Capture) (s : State) : List Datum → Option State
  | [] => some s
  | k::ks => do loop p (← KeyedRequest.execute s (turn p k)) ks

inductive Looped (p : Capture) : State → List Datum → State → Prop
  | nil : Looped p s [] s
  | cons : KeyedRequest.Steps s (turn p k) t → Looped p t ks z → Looped p s (k::ks) z

variable {s z : State} {p : Capture} {ds : List Datum}

theorem loop_iff : loop p s ds = some z ↔ Looped p s ds z := by
  constructor
  · intro ok
    induction ds generalizing s with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,one,more⟩ := unpack ok
      exact .cons (KeyedRequest.steps_iff.mp one) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => exact repack (KeyedRequest.steps_iff.mpr one) ih

def capture (p : Capture) : Option Unit := do
  let s ← KeyedRequest.execute {} (setup p)
  let _ ← loop p s p.inputs
  return ()

def Captured (p : Capture) :=
  ∃ s z, KeyedRequest.Steps {} (setup p) s ∧ Looped p s p.inputs z

theorem capture_iff : capture p = some () ↔ Captured p := by
  constructor
  · intro ok
    obtain ⟨_,prepared,more⟩ := unpack ok
    obtain ⟨_,ran,_⟩ := unpack more
    exact ⟨_,_,KeyedRequest.steps_iff.mp prepared,loop_iff.mp ran⟩
  · rintro ⟨_,_,prepared,ran⟩
    exact repack (KeyedRequest.steps_iff.mpr prepared) (repack (loop_iff.mpr ran) rfl)

theorem captured_zero {name : String} {r : Reply}
    (ok : KeyedRequest.body s .undef [.primitive (.number .posZero)] (.capture name) =
      some (r,z)) :
    r = .normal .undef ∧ z.history = s.history ∧
    z.data = KeyedTable.assign s.data .update name (.primitive (.number .posZero)) := by
  obtain ⟨_,write,more⟩ := unpack ok
  cases more
  rw [(KeyedRequest.updated write).2]
  exact ⟨rfl,rfl,rfl⟩
end JsProof.Test262.KeyedExtras
