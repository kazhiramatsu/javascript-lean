import Test262OrdinaryDynamicUnicode

/-!
A single finite directive and expectation check is equivalent to executing all modes of the admitted Script. For the Unicode alias case the two final projected global objects differ even though the same guard succeeds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open Objects (Object Descriptor)
open GeneratorMeta (key num str fn functionProto V unpack repack ascii)
open LexicalDynamic (Frame Body Generated call_eval invoke construct construct_iff callable
  created mapped freshRealm install globalAfter named declare put)
open FunctionAccess (Mode)
open Values (Text)

inductive Program where
  | build (site : Site) (directive : Bool) (n : Nat)
  | arguments (directive : Bool)
  | unicode (aliasing : Bool) (expected : Text)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .build s .. => s.mode
  | .arguments _ | .unicode false _ => .sloppy
  | .unicode true _ => .both

def sameMode : Mode → Mode → Bool
  | .both,.both | .sloppy,.sloppy | .strict,.strict => true
  | _,_ => false

theorem sameMode_iff {a b} : sameMode a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> cases h <;> rfl

def run (strict : Bool) : Program → Option Report
  | .build s d n => compile s strict d n
  | .arguments d => rejectName strict d
  | .unicode aliasing want => inspect aliasing strict want

def required (strict : Bool) : Program → Report
  | .build s _ n => expected s strict n
  | .arguments _ => bindFailure
  | .unicode aliasing _ => declaration aliasing strict

def Observed (strict : Bool) (p : Program) :=
  run strict p = some (required strict p)

def check : Program → Bool
  | .build site d _ => decide (d = site.expectsSyntax)
  | .arguments d => d
  | .unicode _ want => decide (want = ascii "function")

theorem check_iff {p : Program} {strict}
    (runMode : p.mode.includes strict = true) :
    check p = true ↔ Observed strict p := by
  cases p with
  | build s d n => exact ⟨fun h => compiled_iff.mpr (of_decide_eq_true h), fun h => decide_eq_true (compiled_iff.mp h)⟩
  | arguments d =>
    cases strict with
    | true => cases runMode
    | false => exact ⟨fun h => (name_early ..).mpr (.inr h),fun h =>
        ((name_early ..).mp h).resolve_left (by decide)⟩
  | unicode aliasing want =>
    have chosen : (aliasing || !strict) = true := by
      cases aliasing <;> cases strict <;> first | rfl | cases runMode
    change decide _ = true ↔ inspect aliasing strict want = some (declaration aliasing strict)
    rw [declared,chosen,Bool.true_and]
    split
    · rename_i h; exact ⟨fun _ => rfl,fun _ => h⟩
    · rename_i h; exact ⟨fun a => False.elim (h a),fun a => (by cases a)⟩

theorem all_modes (p : Program) :
    check p = true ↔ ∀ b, p.mode.includes b = true → Observed b p := by
  constructor
  · exact fun ok _ allowed => (check_iff allowed).mp ok
  · intro every
    have someMode : ∃ b, p.mode.includes b = true := by
      cases p.mode with
      | both | sloppy => exact ⟨false,rfl⟩
      | strict => exact ⟨true,rfl⟩
    obtain ⟨b,allowed⟩ := someMode
    exact (check_iff allowed).mpr (every b allowed)

end JsProof.Test262.OrdinaryDynamic
