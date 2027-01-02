import FlowKeyedGroupObserve

/-!
A failed next and a failed callback have different close behavior.
A Test262Error is accepted only with the recorded identity. The
extra budget is additive to the original source-specific limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


def finish (m : Mode) (h : Memory) (gs : Rows) :
    Option Expected → Objects.Completion Unit → Query.Op (Option Output)
  | none,.normal () => (materialize m h gs).bind fun o => .done (some o)
  | some .typeError,.typeError => .done none
  | some .testError,.throwValue (.object i) => insist (decide (h.extra.error = some i)) (.done none)
  | _,_ => .blocked "unexpected group completion"

theorem finish_eq (m : Mode) (h : Memory) (gs : Rows) (e : Option Expected)
    (c : Objects.Completion Unit) :
    Query.eval (finish m h gs e c) = KeyedGroup.finish m h gs e c := by
  cases e with
  | none =>
    cases c with
    | normal =>
      rw [finish,Query.bind,materialize_eq,KeyedGroup.finish];rfl
    | _ => rfl
  | some e =>
    cases e with
    | typeError => cases c <;> rfl
    | testError =>
      cases c with
      | throwValue v =>
        cases v with
        | object => rw [finish,Query.test,KeyedGroup.finish];rfl
        | _ => rfl
      | _ => rfl

theorem finish_iff {e : Option Expected} {result : Objects.Completion Unit} :
    Query.eval (finish m h gs e result) = some u ↔ Completed m h gs e result u := by
  refine ⟨fun ok => finish_sound ((finish_eq ..).symm.trans ok),?_⟩
  intro ok
  cases ok with
  | normal made => rw [finish,Query.bind,materialize_iff.mpr made];rfl
  | typeError => rfl
  | testError hit => rw [finish,Query.test];exact repack (passed hit) rfl

def drive (fuel : Nat) (x : Exercise) : Query.Op (Finished x) :=
  (setup x).bind fun (req,h) =>
  KeyedGrouping.executeAt req (methods x) (programs x) (limit x.source + fuel)
    (Keyed.Groups.start x.mode) h

theorem drive_eq (fuel : Nat) (x : Exercise) :
    Query.eval (drive fuel x) = (do
      let (req,h) ← KeyedGroup.setup x
      Keyed.Groups.run req (methods x) (limit x.source + fuel) h (Keyed.Groups.start x.mode)) := by
  rw [drive,Query.bind,setup_eq]
  apply continue_eq;rintro ⟨req,h⟩
  exact KeyedGrouping.executeAt_eq (models x) ..

theorem drive_sound (ok : Query.eval (drive fuel x) = some out) : Derived x out := by
  rw [drive_eq] at ok
  obtain ⟨⟨_,_⟩,made,ran⟩ := unpack ok
  exact ⟨_,_,made,Keyed.Groups.run_sound ran⟩

theorem drive_complete (ok : Derived x out) :
    Enough fun n => Query.eval (drive n x) = some out := by
  obtain ⟨req,h,made,ran⟩ := ok
  obtain ⟨cut,yes⟩ := ran.complete
  refine ⟨cut,?_⟩
  intro n le
  rw [drive_eq]
  exact repack made (yes _ (Nat.le_trans le (Nat.le_add_left _ _)))

theorem drive_iff : (∃ n, Trace (drive n x) () out ()) ↔ Derived x out :=
  ⟨fun ⟨_,run⟩ => drive_sound (Query.trace.mp run),
    fun ok => ((drive_complete ok).map fun _ hit => Query.trace.mpr hit).once⟩

def exercise (fuel : Nat) (x : Exercise) : Query.Op Unit :=
  (drive fuel x).bind fun endState =>
  insist (decide (endState.heap.extra.poison = false)) <|
  (finish x.mode endState.heap endState.rows x.expected endState.result).bind fun answer =>
    verify x.mode endState.heap.extra answer x.checks

theorem exercise_eq (x : Exercise) :
    Query.eval (exercise 0 x) = evaluate x := by
  have fixed : Query.eval (drive 0 x) = KeyedGroup.drive x := drive_eq ..
  rw [exercise,Query.bind,fixed,evaluate]
  apply continue_eq;intro _
  rw [Query.test]
  apply continue_eq;intro _
  rw [Query.bind,finish_eq]
  exact continue_eq fun _ => verify_eq ..

theorem exercise_sound (ok : Trace (exercise fuel x) () () ()) : Satisfied x := by
  rw [Trace,Query.trace,exercise,Query.bind] at ok
  obtain ⟨f,ran,rest⟩ := unpack ok
  rw [Query.test] at rest
  obtain ⟨_,clear,rest⟩ := unpack rest
  rw [Query.bind] at rest
  obtain ⟨_,ended,checked⟩ := unpack rest
  exact ⟨f,_,drive_sound ran,f.valid,of_decide_eq_true (guarded clear),
    finish_iff.mp ended,verify_iff.mp checked⟩

theorem exercise_complete (ok : Satisfied x) :
    Enough fun n => Trace (exercise n x) () () () := by
  obtain ⟨f,answer,ran,_,clear,ended,checked⟩ := ok
  apply (drive_complete ran).map
  intro n yes
  rw [Trace,Query.trace,exercise,Query.bind,yes]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.test]
  apply repack (passed clear)
  rw [Query.bind]
  exact repack (finish_iff.mpr ended) (verify_iff.mpr checked)

end JsProof.Test262.KeyedGroupComposition
