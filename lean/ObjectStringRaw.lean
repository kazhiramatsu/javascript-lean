import ObjectStringRawScan

/-! Generic String.raw interpreter. The effect interface supplies
ToObject, [[Get]], ToIntegerOrInfinity and ToString. The relation
does not mention the interpreter's budget. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.StringRaw
open Values (Text)
open Compound (chain)
variable {S : Type}

def invoke (ops : Ops S) (h : Heap S) (template : Value) (args : List Value) (fuel : Nat) :=
  chain (prepare ops h template) fun p t =>
    scan ops p.source t 0 args [] p.count fuel

inductive Executes (ops : Ops S) (h : Heap S) (template : Value) (args : List Value) :
    Outcome S Text → Nat → Prop where
  | typeError : Prepared ops h template (.typeError,t) →
      Executes ops h template args (.typeError,t) 0
  | thrown : Prepared ops h template (.throwValue e,t) →
      Executes ops h template args (.throwValue e,t) 0
  | ready {p : Plan} : Prepared ops h template (.normal p,t) →
      Visits ops p.source t 0 args [] p.count out n → Executes ops h template args out n

variable {ops : Ops S} {h t : Heap S} {template : Value} {args : List Value}
  {fuel work other : Nat} {s : Text} {out result : Outcome S Text}

theorem invoke_iff : invoke ops h template args fuel = some out ↔
    ∃ work, Executes ops h template args out work ∧ work ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    have prepared := prepare_iff.mp start
    cases c with
    | typeError => cases rest; exact ⟨0,.typeError prepared,Nat.zero_le _⟩
    | throwValue => cases rest; exact ⟨0,.thrown prepared,Nat.zero_le _⟩
    | normal plan =>
      obtain ⟨cost,steps,room⟩ := scan_iff.mp rest
      exact ⟨cost,.ready prepared steps,room⟩
  · rintro ⟨cost,run,room⟩
    cases run with
    | typeError start | thrown start => rw [invoke,prepare_iff.mpr start]; rfl
    | ready start steps => rw [invoke,prepare_iff.mpr start]; exact steps.run room

theorem Executes.deterministic (a : Executes ops h template args out work)
    (b : Executes ops h template args result other) : out = result :=
  Option.some.inj ((invoke_iff.mpr ⟨_,a,Nat.le_add_right _ other⟩).symm.trans
    (invoke_iff.mpr ⟨_,b,Nat.le_add_left _ work⟩))

theorem Executes.normal (ok : Executes ops h template args (.normal s,t) work) :
    ∃ p u, Prepared ops h template (.normal p,u) ∧
      Visits ops p.source u 0 args [] p.count (.normal s,t) work ∧ work = p.count := by
  cases ok with
  | ready start steps => exact ⟨_,_,start,steps,steps.count⟩

theorem more_fuel (ok : invoke ops h template args fuel = some out) (room : fuel ≤ other) :
    invoke ops h template args other = some out := by
  obtain ⟨w,run,limit⟩ := invoke_iff.mp ok
  exact invoke_iff.mpr ⟨w,run,Nat.le_trans limit room⟩

end JsProof.Objects.StringRaw
