import FlowTemporalBrandReceiver

/-!
One caught TypeError per receiver, after loading the saved arguments.
Split and rejoin trials at any boundary without resetting allocator,
descriptor, array or symbol state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

variable {args : Arguments} {arg : Option Argument} {x : Receiver} {xs ys : List Receiver}

def attempt (r : TemporalBrand.Realm) (s : Site) (args : Arguments) (x : Receiver) :
    Code S Unit :=
  (receiver r s x).bind fun self => seq (loadArgs args) (reject s self)

theorem attempt_iff (bare : Bare r s w) (stable : Retained w arg args) :
    Runs sys (attempt r s args x) w () t ↔
    ∃ self, ReceiverStep r s w x self t ∧ Loaded t arg (values args) ∧
      FailedBeforeBody t s self (values args) := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨self,_,eval,tail⟩
    have step := (receiver_iff bare).mp eval
    obtain ⟨_,got,observed⟩ := seq_iff.mp tail
    obtain ⟨load,valid⟩ := arguments_ok (sys := sys) (stable _ (receiver_preserves step))
    cases (deterministic load got).2
    obtain ⟨denied,rfl⟩ := (reject_iff (args := values args)).mp observed
    exact ⟨self,step,valid,denied⟩
  · rintro ⟨self,step,_,denied⟩
    have load := (arguments_ok (sys := sys) (stable _ (receiver_preserves step))).1
    exact ⟨_,_,(receiver_iff bare).mpr step,Runs.bind load (reject_iff.mpr ⟨denied,rfl⟩)⟩

def trials (r : TemporalBrand.Realm) (s : Site) (args : Arguments) :
    List Receiver → Code S Unit := Flow.Series.compile (attempt r s args)

theorem trials_iff (bare : Bare r s w) (stable : Retained w arg args) :
    Runs sys (trials r s args xs) w () t ↔ Attempts r s arg (values args) w xs t := by
  induction xs generalizing w with
  | nil =>
    rw [trials,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun ok => by cases ok; rfl⟩
  | cons x xs ih =>
    rw [trials,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨_,ev,got,rejected⟩ := (attempt_iff bare stable).mp first
      have more := receiver_preserves ev
      exact .next ev got rejected ((ih (bare.preserved more) (retain stable more)).mp tail)
    · intro ok
      cases ok with
      | next ev got denied rest =>
        have more := receiver_preserves ev
        exact ⟨_,(attempt_iff bare stable).mpr ⟨_,ev,got,denied⟩,
          (ih (bare.preserved more) (retain stable more)).mpr rest⟩

theorem append_iff :
    TemporalWorld.Trace (trials r s args (xs ++ ys)) w () t ↔
      ∃ mid, TemporalWorld.Trace (trials r s args xs) w () mid ∧
        TemporalWorld.Trace (trials r s args ys) mid () t :=
  Flow.Series.trace_append

theorem effects {vs : List V} (all : Attempts r s arg vs w xs t) :
    w.extendsHeap t ∧ xs.all (Receiver.invalid s.gate) = true := by
  induction all with
  | nil => exact ⟨World.unchanged _,rfl⟩
  | next ev _ denied _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨World.append (receiver_preserves ev) ih.1,unaccepted ev denied,ih.2⟩

end JsProof.Test262.TemporalBrandComposition
