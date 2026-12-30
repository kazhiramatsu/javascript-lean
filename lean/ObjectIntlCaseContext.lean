import ObjectStringCase
import ObjectStringNormalizeLookup
import RegExpPropertyData10

/-!
Unicode 17.0.0 §3.13.1 Table 3-17. The first point satisfying
the test may itself be a starter or an above mark. Only intervening
points may not have class zero or 230. All inputs are original scalars
or unpaired code units, ordered nearest first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Strings.SpecialCase
open Casing (Points)
open Normalization (ccc)
open RegExp.Property.UCD (item433)

def soft (n : Nat) := item433.table.contains n

theorem named : "Soft_Dotted" ∈ item433.names := .head _

def blocks (x : Nat) := decide (ccc x = 0 ∨ ccc x = 230)
def passes (x : Nat) := ccc x ≠ 0 ∧ ccc x ≠ 230

def near (p : Nat → Bool) : Points → Bool
  | [] => false
  | x::xs => p x || (!blocks x && near p xs)

inductive Reaches (p : Nat → Bool) : Points → Prop where
  | hit : p x = true → Reaches p (x::xs)
  | skip : passes x → Reaches p xs → Reaches p (x::xs)

variable {p : Nat → Bool} {x : Nat} {xs : Points}

theorem not_blocked : (!blocks x) = true ↔ passes x := by
  rw [Bool.not_eq_true',blocks,decide_eq_false_iff_not]
  exact ⟨fun h => ⟨fun eq => h (.inl eq),fun eq => h (.inr eq)⟩,
    fun h eq => eq.elim h.1 h.2⟩

theorem near_iff : near p xs = true ↔ Reaches p xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | cons y ys ih =>
    rw [near,Bool.or_eq_true,Bool.and_eq_true,not_blocked,ih]
    constructor
    · rintro (hit | ⟨pass,found⟩)
      · exact .hit hit
      · exact .skip pass found
    · intro yes
      cases yes with
      | hit h => exact .inl h
      | skip a b => exact .inr ⟨a,b⟩

theorem blocked (stop : ccc x = 0 ∨ ccc x = 230) (p : Nat → Bool) (tail : Points) :
    near p (x::tail) = p x := by
  rw [near,blocks,decide_eq_true stop];cases p x <;> rfl

theorem intervening (pass : passes x) (notIt : p x = false) (tail : Points) :
    near p (x::tail) = near p tail := by
  rw [near,notIt,not_blocked.mpr pass];rfl

theorem located (p : Nat → Bool) (xs : Points) :
    Reaches p xs ↔ ∃ middle y tail,
      xs = middle ++ y :: tail ∧ (∀ m ∈ middle, passes m) ∧ p y = true := by
  constructor
  · intro hit
    induction hit with
    | @hit y ys yes => exact ⟨[],y,ys,rfl,(fun _ h => by cases h),yes⟩
    | @skip x xs free _ ih =>
      obtain ⟨middle,y,tail,rfl,rest,yes⟩ := ih
      refine ⟨x::middle,y,tail,rfl,?_,yes⟩
      intro z hz
      cases hz with
      | head => exact free
      | tail _ e => exact rest _ e
  · rintro ⟨middle,y,tail,rfl,free,yes⟩
    induction middle with
    | nil => exact .hit yes
    | cons x xs ih =>
      exact .skip (free _ (.head _)) (ih (fun z h => free z (.tail _ h)))

def afterI := near (fun x => decide (x = 0x49))
def beforeDot := near (fun x => decide (x = 0x307))
def afterSoft := near soft
def moreAbove := near (fun x => decide (ccc x = 230))

theorem afterI_iff : afterI xs = true ↔ Reaches (fun x => decide (x = 0x49)) xs := near_iff
theorem beforeDot_iff : beforeDot xs = true ↔
    Reaches (fun x => decide (x = 0x307)) xs := near_iff
theorem afterSoft_iff : afterSoft xs = true ↔ Reaches soft xs := near_iff
theorem moreAbove_iff : moreAbove xs = true ↔
    Reaches (fun x => decide (ccc x = 230)) xs := near_iff

end JsProof.Objects.Strings.SpecialCase
