import Test262ErrorCauseWitness

/-!
The pinned nativeErrors.js contains Error and six NativeErrors in order. For each iteration the source creates either one error followed by four checks, or four independent calls with distinct options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target)
open ErrorRender (noGetters)

inductive Group where
  | error | aggregate | native
  deriving Repr, Lean.ToExpr

def Group.nativeLoop : Group → Bool
  | .native => true
  | _ => false

def Group.targets : Group → List ErrorIdentity.Kind
  | .native => ErrorIdentity.standard
  | .error => [.basic .error]
  | .aggregate => [.aggregate]

structure Attributes where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Attributes.valid (x : Attributes) := x.writable && !x.enumerable && x.configurable

def Attributes.matches (x : Attributes) :=
  ∀ v, hidden v = .data v x.writable x.enumerable x.configurable

theorem matches_iff : flags.valid = true ↔ Attributes.matches flags := by
  constructor
  · intro ok
    cases flags with
    | mk w e c =>
      cases w <;> cases e <;> cases c <;> first | exact fun _ => rfl | cases ok
  · intro ok
    have eq := ok .undef
    obtain ⟨_,a,b,c⟩ := Descriptor.data.inj eq
    rw [Attributes.valid,← a,← b,← c];rfl

structure Program where
  group : Group
  message : Text
  cause : Option Text
  flags : Attributes
  deriving Repr, Lean.ToExpr

def Program.operations (p : Program) : List Operation :=
  match p.cause with
  | none => [.message]
  | some s => [.cause s,.noOptions,.explicit] ++ if p.group.nativeLoop then [.empty] else []

def Program.jobs (p : Program) : List Task :=
  p.group.targets.flatMap fun k => p.operations.map fun op => ⟨k,p.message,op⟩

def base := (place seed false emptyInput).2

theorem initial : Ready base := ErrorIdentity.ready.placed false emptyInput

theorem available (g : Group) (k : ErrorIdentity.Kind) (member : k ∈ g.targets) :
    Supplied base k := by
  cases k with
  | basic => trivial
  | aggregate => exact ErrorIdentity.place_node _ _ _
  | suppressed =>
    cases g <;> simp only [Group.targets,ErrorIdentity.standard,List.mem_cons,List.not_mem_nil,
      reduceCtorEq,or_self] at member

def CanStart (task : Task) := Supplied base task.kind ∧ Strings.allowed task.message = true

theorem batch {k : ErrorIdentity.Kind} (start : Supplied base k) (ops : List Operation)
    (valid : Strings.allowed m = true) :
    ∀ task ∈ ops.map (fun op => Task.mk k m op), CanStart task := by
  induction ops with
  | nil => intro task bad;cases bad
  | cons op tail ih =>
    intro task hit
    cases hit with
    | head => exact ⟨start,valid⟩
    | tail _ seen => exact ih _ seen

theorem combine (ks : List ErrorIdentity.Kind) (valid : Strings.allowed m = true)
    (ops : List Operation) (start : ∀ k ∈ ks, Supplied base k) :
    ∀ task ∈ ks.flatMap (fun k => ops.map (fun op => Task.mk k m op)), CanStart task := by
  induction ks with
  | nil => intro task bad;cases bad
  | cons k tail ih =>
    intro task hit
    rw [List.flatMap_cons,List.mem_append] at hit
    cases hit with
    | inl current => exact batch (start k (.head _)) ops valid _ current
    | inr later => exact ih (fun x member => start x (.tail _ member)) task later

theorem plan (p : Program) (valid : Strings.allowed p.message = true) :
    ∀ task ∈ p.jobs, Supplied base task.kind ∧ Strings.allowed task.message = true :=
  combine p.group.targets valid p.operations (available p.group)

theorem length (p : Program) :
    p.jobs.length = p.group.targets.length * p.operations.length := by
  unfold Program.jobs
  induction p.group.targets with
  | nil => rw [List.length_nil,Nat.zero_mul];rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem native_count (m c : Text) (flags : Attributes) :
    (Program.mk .native m (some c) flags).jobs.length = 28 ∧
    (Program.mk .native m none flags).jobs.length = 7 := ⟨rfl,rfl⟩

def admissible (p : Program) := Strings.allowed p.message &&
  match p.cause with
  | some s => Strings.allowed s
  | none => true

def approved (native : Bool) (p : Program) :=
  decide (p.group.nativeLoop = native) && admissible p && p.flags.valid

def Observed (native : Bool) (p : Program) :=
  p.group.nativeLoop = native ∧ admissible p = true ∧ p.flags.matches ∧
    ∃ t, Sequence base p.jobs t ∧ Ready t ∧ Extension base t

theorem admissible_message {p : Program} (ok : admissible p = true) : Strings.allowed p.message = true := by
  rw [admissible,Bool.and_eq_true] at ok
  exact ok.1

theorem approved_iff : approved native p = true ↔ Observed native p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,matches_iff]
  exact ⟨fun ⟨⟨profile,yes⟩,attrs⟩ =>
    ⟨profile,yes,attrs,run initial _ (plan p (admissible_message yes))⟩,
    fun ⟨profile,yes,attrs,_⟩ => ⟨⟨profile,yes⟩,attrs⟩⟩

end JsProof.Test262.ErrorCause
