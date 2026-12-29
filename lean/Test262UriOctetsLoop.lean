import Test262UriOctetsDecode

/-!
Exact nested iterations for the three continuations. Each decoder call is followed by construction of the expected string, and its normal result equals that string, so the error-reporting arm stays unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)
open UriCodec (Mode escape Decodes)
open UriSurrogates (Make make_one make_two decoder)
open UriLiteral (Call)
open NumericSpaces (Steps)

structure Program where
  mode : Mode
  width : Width
  deriving Repr,DecidableEq,Lean.ToExpr

def Visit (p : Program) (a b : Nat) :=
  match p.width with
  | .two => Two p.mode a b
  | .three => Formatted b ∧ Steps (Three p.mode a b) 192 128
  | .four => Formatted b ∧ Steps (fun c => Formatted c ∧ Steps (Four p.mode a b c) 192 128) 192 128

inductive Row (p : Program) (a b : Nat) : Prop where
  | skipPair (early : skip p.width a b = true)
  | inspect (live : Live p.width a b) (read : Visit p a b)

def First (p : Program) (a : Nat) :=
  Formatted a ∧ Steps (Row p a) 192 128

theorem following (ok : ∀ c, cont c → prop c) : Steps prop 192 128 :=
  Steps.complete prop 128 64 (by decide) (fun c lo hi => ok c ⟨lo,hi⟩)

theorem visit (p : Program) (h : Live p.width a b) : Visit p a b := by
  obtain ⟨m,k⟩ := p
  cases k with
  | two => exact decoded2 m h
  | three => exact ⟨format (small h.next),following (fun _ => decoded3 m h)⟩
  | four =>
    refine ⟨format (small h.next),following (fun c third =>
      ⟨format (small third),following (fun d last => ?_)⟩)⟩
    have good := range4 h third last
    exact decoded4 m h.lo h.hi h.next third last (Nat.le_trans (by decide) good.1) good.2

theorem stop_bound (k : Width) : k.stop ≤ 256 := by cases k <;> decide

theorem every (p : Program) : Steps (First p) p.width.stop p.width.first := by
  apply Steps.complete (First p) p.width.first p.width.size
    (Nat.le_trans (stop_bound p.width) (by decide))
  intro a lo hi
  refine ⟨format (Nat.lt_of_lt_of_le hi (stop_bound p.width)),following (fun b ok => ?_)⟩
  cases eq : skip p.width a b with
  | true => exact .skipPair eq
  | false =>
    have live : Live p.width a b := ⟨lo,hi,ok,eq⟩
    exact .inspect live (visit p live)

theorem Row.live (body : Row p a b) (taken : skip p.width a b = false) : Visit p a b := by
  cases body with
  | skipPair yes => rw [yes] at taken;cases taken
  | inspect _ result => exact result

/-- A valid supplementary interval deliberately skipped by the four-byte
script. No assertion or event in the pinned test covers these inputs. -/
theorem additional (m : Mode) (lo : 0x90 ≤ b) (hi : b < 0xA0) (third : cont c) (last : cont d) :
    skip .four 0xF0 b = true ∧ Four m 0xF0 b c d := by
  have lower : 16 ≤ b-128 := Nat.sub_le_sub_right lo 128
  have upper : b-128 < 32 := by
    have sum : 128 + (b-128) < 128 + 32 := by
      rw [Nat.add_sub_of_le (Nat.le_trans (by decide) lo)]
      exact hi
    exact Nat.lt_of_add_lt_add_left sum
  have zeroLead : head .four 0xF0 b = b-128 := Nat.zero_add _
  rw [← zeroLead] at lower upper
  exact ⟨by rw [skip,decide_eq_true (Nat.le_of_lt_succ hi)];rfl,
    decoded4 m (Nat.le_refl _) (by decide)
      ⟨Nat.le_trans (by decide) lo,Nat.lt_trans hi (by decide)⟩ third last
      (atLeast (atLeast lower)) (Nat.lt_trans (below (below upper third) last) (by decide))⟩

end JsProof.Test262.UriOctets
