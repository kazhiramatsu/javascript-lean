import FlowBufferLimitRequest

/-!
This is a host-conditional diagnostic. A generous policy succeeds
at the first allocation and thereby falsifies the assertion. A missing
answer has no execution, whereas an explicit rejection records the
allocation attempt. Both limits are checked in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferLimitComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferLimit
open BufferBuildComposition (construct validate)
variable {h : Host} {m : Amount} {p : BufferLimit.Program} {strict : Bool}
  {out : Step Fresh} {results : List (Step Fresh)}


def program (h : Host) (p : BufferLimit.Program) :=
  Flow.Events.compile (trial h p) [.seven,.largest]

theorem program_iff : Sample.Seen (program h p) results ↔ Necessary p h ∧ results = Output p := by
  rw [program,Sample.cons]
  constructor
  · rintro ⟨a,tail,first,rest,rfl⟩
    obtain ⟨b,remaining,second,last,rfl⟩ := Sample.cons.mp rest
    obtain rfl := Sample.nil.mp last
    obtain ⟨small,rfl⟩ := checked.mp first
    obtain ⟨large,rfl⟩ := checked.mp second
    exact ⟨⟨small,large⟩,rfl⟩
  · rintro ⟨⟨first,second⟩,rfl⟩
    exact ⟨_,_,checked.mpr ⟨first,rfl⟩,Sample.cons.mpr
      ⟨_,_,checked.mpr ⟨second,rfl⟩,Sample.nil.mpr rfl,rfl⟩,rfl⟩

theorem original :
    Sample.Seen (program h p) results ↔ BufferBuild.Checked h p.tests results :=
  program_iff.trans (BufferLimit.pass_iff ..).symm

theorem cutoff (n : Nat) (p : BufferLimit.Program) :
    Sample.Seen (program (Capacity.limit n).host p) (Output p) ↔ n < Amount.seven.value :=
  original.trans (Capacity.caught_iff ..)

def Counter (p : BufferLimit.Program) (h : Host) : Prop :=
  Sample.Seen (request h p .seven) (.ok (fresh p .seven),reached p .seven) ∧
    ¬ ∃ out, Sample.Seen (program h p) out

theorem counter_iff : Counter p h ↔ BufferLimit.Counter p h := by
  constructor
  · rintro ⟨done,blocked⟩
    refine ⟨created.mp done,?_⟩
    rintro ⟨_,ok⟩
    exact blocked ⟨_,original.mpr ok⟩
  · rintro ⟨done,blocked⟩
    refine ⟨created.mpr done,?_⟩
    rintro ⟨_,ok⟩
    exact blocked ⟨_,original.mp ok⟩

theorem counter (yes : need h p .seven = some true) : Counter p h := by
  refine ⟨admitted.mpr yes,?_⟩
  rintro ⟨_,done⟩
  cases yes.symm.trans (program_iff.mp done).1.1

structure Contrast (p : BufferLimit.Program) : Prop where
  limited : Sample.Seen (program small p) (Output p)
  generous : Counter p ample
  conditional : ∀ h out, Sample.Seen (program h p) out ↔ Necessary p h ∧ out = Output p
  bound : ∀ n, Sample.Seen (program (Capacity.limit n).host p) (Output p) ↔
    n < Amount.seven.value

theorem contrast_iff : Contrast p ↔ BufferLimit.Contrast p := by
  constructor
  · intro tests
    exact ⟨fun m => ⟨m.exact,m.index⟩,original.mp tests.limited,
      counter_iff.mp tests.generous,fun h out => original.symm.trans (tests.conditional h out),
      fun n => original.symm.trans (tests.bound n)⟩
  · intro tests
    exact ⟨original.mpr tests.limited,counter_iff.mpr tests.admitted,
      fun h out => original.trans (tests.conditional h out),fun n => original.trans (tests.cutoff n)⟩

theorem contrast (ok : check p = true) : Contrast p := by
  obtain ⟨both,allow⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨first,second⟩ := Bool.and_eq_true _ _ |>.mp both
  exact ⟨program_iff.mpr ⟨⟨eq_of_beq first,eq_of_beq second⟩,rfl⟩,
    counter (eq_of_beq allow),fun _ _ => program_iff,fun n => cutoff n p⟩

def Diagnostic (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Contrast p

theorem diagnostic_iff {src : String} :
    Diagnostic strict src ↔ BufferLimit.Diagnostic strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    exact ⟨ts,p,tokens,read,contrast_iff.mp done⟩
  · rintro ⟨ts,p,tokens,read,done⟩
    exact ⟨ts,p,tokens,read,contrast_iff.mpr done⟩

theorem diagnostic {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,contrast ok⟩

end JsProof.Test262.BufferLimitComposition
