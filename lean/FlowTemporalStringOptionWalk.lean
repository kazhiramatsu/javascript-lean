import FlowTemporalStringOptionThrow

/-!
Each caught exception starts the next callback in the heap left
by its predecessor. The seven negative inputs consume exactly one
symbol. This theorem applies to all splits of the negative list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

variable {xs ys : List Sample}

def symbols : List Sample → Nat
  | [] => 0
  | s::xs => (if s = .symbol then 1 else 0) + symbols xs

theorem thrown_frame (clean : Clear r w) (h : Throws strict r e p a arg i args s w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol + (if s = .symbol then 1 else 0) := by
  obtain ⟨_,start,_,_,raised,_⟩ := h.body
  obtain ⟨ext,sym⟩ := entry_frame clean start
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  refine ⟨World.append ext (World.push_preserves _ _ _),?_⟩
  by_cases same : s = .symbol
  · rw [ite_eq_left same] at sym ⊢; exact sym
  · rw [ite_eq_right same] at sym ⊢; exact sym

def trials (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalStringOption.Program)
    (a : Point) (arg : Option Point) (i : ObjectId) (args : List V) (xs : List Sample) :
    Code S Unit :=
  Flow.Series.compile (trial strict r e p a arg i args) xs

theorem append :
    TemporalWorld.Trace (trials strict r e p a arg i args (xs ++ ys)) w () z ↔
      ∃ mid, TemporalWorld.Trace (trials strict r e p a arg i args xs) w () mid ∧
        TemporalWorld.Trace (trials strict r e p a arg i args ys) mid () z :=
  Flow.Series.trace_append

theorem trials_iff (clean : Clear r w) (ctx : Bound r w p a arg i args)
    (ok : Strings.allowed p.reply = true) :
    Flow.Runs sys (trials strict r e p a arg i args xs) w () z ↔
      Walk strict r e p a arg i args xs w z := by
  induction xs generalizing w with
  | nil =>
    rw [trials,Flow.Series.empty]
    exact ⟨fun h => (by cases h; exact .nil),fun h => by cases h; rfl⟩
  | cons s xs ih =>
    rw [trials,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩
      have h := (trial_iff clean ctx ok).mp first
      have ext := (thrown_frame clean h).1
      exact .step h ((ih (clean.preserved ext) (ctx.later ext)).mp tail)
    · intro run
      cases run with
      | step h rest =>
        have ext := (thrown_frame clean h).1
        exact ⟨_,(trial_iff clean ctx ok).mpr h,
          (ih (clean.preserved ext) (ctx.later ext)).mpr rest⟩

theorem walk_frame (clean : Clear r w)
    (h : Walk strict r e p a arg i args xs w z) :
    w.extendsHeap z ∧ z.symbol = w.symbol + symbols xs := by
  induction h with
  | nil => exact ⟨World.unchanged _,rfl⟩
  | step first _ ih =>
    obtain ⟨ext,one⟩ := thrown_frame clean first
    obtain ⟨tail,more⟩ := ih (clean.preserved ext)
    exact ⟨World.append ext tail,by rw [more,one,Nat.add_assoc,symbols]⟩

theorem negatives_frame (clean : Clear r w)
    (h : Walk strict r e p a arg i args negatives w z) :
    w.extendsHeap z ∧ z.symbol = w.symbol + 1 :=
  walk_frame clean h

end JsProof.Test262.TemporalStringOptionComposition
