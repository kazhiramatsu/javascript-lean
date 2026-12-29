import Test262AtomicLockFreeExecute

/-!
The dense includes test uses SameValueZero. Each selected index produces a separate comparison, and each BigInt callback has its own observed binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

inductive Profile where
  | corners | stable | big
  deriving Lean.ToExpr, Repr, DecidableEq

def Profile.fixed8 : Profile → Bool
  | .corners => false
  | _ => true

structure Program where
  profile : Profile
  code : List Command
  deriving Lean.ToExpr, Repr

def numeric (i : Nat) : Input := .number (.literal false i 0)

def includes (i : Nat) : Bool :=
  [1,2,4,8].any fun n => (Number.ofNat n).sameValueZero (.ofNat i)

def indices := (List.range 12).filter fun i => !(includes i)

def iteration (message : Text) : List Command :=
  indices.map fun n => .compare (.query (numeric n)) (.flag false) message

theorem selected : indices = [0,3,5,6,7,9,10,11] := by rfl

theorem all_iterations : ∀ i ∈ List.range 12,
    (Number.ofNat i).lt (.ofNat 12) = true ∧
    Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)) := by
  have all : (List.range 12).all (fun i => (Number.ofNat i).lt (.ofNat 12) &&
      decide (Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)))) = true :=
    by kernel_rfl
  intro i mem
  obtain ⟨less,step⟩ := (Bool.and_eq_true _ _).mp ((Values.checked_all _ _).mp all i mem)
  exact ⟨less,of_decide_eq_true step⟩

theorem exit_for : (Number.ofNat 12).lt (.ofNat 12) = false := rfl

theorem no_field (member : i ∈ indices) (stable : Bool) (s : State) :
    query stable s (numeric i) = some (.fixed false,{s with position := s.position+1}) := by
  rw [selected] at member
  repeat
    cases member
    · rfl
    rename_i member
  cases member

def widthCommands (e : Element) (label : Text) : List Command :=
  [.assign .observed (.width e),.compare (.query (.width e)) (.saved .observed) label,
    .discard .observed]

def bigCode (label : Text) := widthCommands .bigInt64 label ++ widthCommands .bigUint64 label

def bigProbe (label : Text) : Comparison :=
  ⟨.answer (.field (.eight 0)),.answer (.field (.eight 0)),label⟩

theorem widths (label : Text) :
    ∃ t, Executed true {} (bigCode label) [bigProbe label,bigProbe label] t ∧
      t.position = 4 ∧ t.slots .observed = none :=
  ⟨_,executed_iff.mp rfl,rfl,rfl⟩

theorem need_stability (label : Text) :
    ∃ log t a c, Executed false {} (bigCode label) log t ∧ c ∈ log ∧ ¬ c.holds a := by
  let first : Comparison := ⟨.answer (.field (.eight 1)),.answer (.field (.eight 0)),label⟩
  let last : Comparison := ⟨.answer (.field (.eight 3)),.answer (.field (.eight 2)),label⟩
  refine ⟨[first,last],_,fun f => decide (f = .eight 0),first,executed_iff.mp rfl,.head _,?_⟩
  intro no
  cases no

def run (_strict : Bool) (p : Program) : Option Nat := do
  let (log,_) ← execute p.profile.fixed8 {} p.code
  guard (log.all Comparison.equal)
  pure log.length

structure Checked (a : Agent) (p : Program) (log : List Comparison) (t : State) : Prop where
  reached : Executed p.profile.fixed8 {} p.code log t
  compared : ∀ c ∈ log, c.holds a

def Runs (_strict : Bool) (p : Program) (n : Nat) : Prop :=
  ∃ log t, n = log.length ∧ ∀ a, Checked a p log t

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    obtain ⟨⟨log,t⟩,ran,rest⟩ := unpack ok
    obtain ⟨_,good,done⟩ := unpack rest
    cases done
    have all := GeneratorMeta.guarded good
    exact ⟨log,t,rfl,fun a => ⟨executed_iff.mp ran,fun c mem =>
      Comparison.valid.mp ((Values.checked_all _ _).mp all c mem) a⟩⟩
  · rintro ⟨log,t,rfl,all⟩
    have good := (Values.checked_all Comparison.equal log).mpr fun c mem =>
      Comparison.valid.mpr fun a => (all a).compared c mem
    refine repack (executed_iff.mpr (all (fun _ => false)).reached) ?_
    refine repack (show guard (log.all Comparison.equal) = some () from ?_) rfl
    rw [guard,ite_eq_left good]
    rfl

end JsProof.Test262.AtomicLockFree
