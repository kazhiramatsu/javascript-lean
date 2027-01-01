import FlowBufferViewTyped

/-!
Use the factory and constructor order of the selected helper.
Each witness includes a VM pass for every iteration. The count is
computed by addition in the plan, then related to the original count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferViewComposition
open Values Objects Objects.Buffers Objects.Buffers.Viewed Flow.Linear Flow.Linear.Sample
open BufferView LinearSweep
open TypedArrays
open TypedArrayFamily (Factory Visits visits_iff)
open TypedArrayStates (target bufferId)
variable {p : BufferView.Program} {strict alias answer : Bool} {arg : Argument} {n : Nat}
  {e : Element} {f : Factory} {b : Batch}


def row (b : Batch) (f : Factory) := sweep (one b f) constructors

theorem row_iff :
    Seen (row b f) n ↔
      Visits (fun e => Prepared e f b.mode ∧ typed b.alias b.mode e f = some b.expected)
        constructors ∧ n = constructors.length := by
  rw [row,visits_iff,counted (ok := fun e =>
      Prepared e f b.mode ∧ typed b.alias b.mode e f = some b.expected)
      (width := 1) (fun _ _ => one_iff),Nat.mul_one]

def helper : Option Batch → Code Unit Nat
  | none => .done 0
  | some batch => sweep (row batch) batch.mode.sources

theorem helper_iff {opt : Option Batch} :
    Seen (helper opt) n ↔ observed opt ∧ n = (opt.map Batch.probes).getD 0 := by
  cases opt with
  | none =>
    rw [helper,done]
    exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | some batch =>
    rw [helper,observed,Batch.Executed,iterates_iff]
    exact counted (fun _ _ => row_iff)

theorem rest_iff {xs : List Probe} :
    Seen (sweep (attempt alias) xs) n ↔ Checked alias xs ∧ n = xs.length := by
  rw [counted (ok := fun t => evaluate alias t.argument = some t.expected) (width := 1)
    (fun _ _ => attempt_iff),Nat.mul_one,← checked_iff,Values.checked_all]
  apply and_congr_left
  intro _
  constructor
  · intro all t inside;rw [Probe.passes,decide_eq_true_eq];exact all _ inside
  · intro all t inside;have yes := all t inside;rw [Probe.passes,decide_eq_true_eq] at yes;exact yes

def program (p : BufferView.Program) := add (helper p.batch) (sweep (attempt p.alias) p.rest)

theorem program_iff (mode : Bool) :
    Sample.Seen (program p) n ↔ BufferView.Runs mode p n := by
  rw [program,add_iff]
  constructor
  · rintro ⟨i,j,l,r,rfl⟩
    obtain ⟨a,rfl⟩ := helper_iff.mp l
    obtain ⟨c,rfl⟩ := rest_iff.mp r
    exact ⟨a,c,rfl⟩
  · rintro ⟨a,c,eq⟩
    exact ⟨_,_,helper_iff.mpr ⟨a,rfl⟩,rest_iff.mpr ⟨c,rfl⟩,eq⟩

def File (p : BufferView.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferView.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mpr ran⟩

theorem check_iff : BufferView.check p = true ↔ File p := by
  rw [BufferView.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferView.lex strict src ts ∧ BufferView.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferView.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferView.lex body = .ok ts) (parsed : BufferView.parse ts = some p)
    (ok : BufferView.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferView.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

def Verified (typed strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferView.lex strict src ts ∧ BufferView.parse ts = some p ∧ File p ∧
    p.typed = typed

theorem verified_iff {typed : Bool} {src : String} :
    Verified typed strict src ↔ BufferView.Verified typed strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done,flag⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran,flag⟩
  · rintro ⟨ts,p,last,tokens,read,ran,flag⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩,flag⟩

theorem verified {raw header body : String} {ts : Runtime.Tokens} {typed : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferView.lex body = .ok ts) (parsed : BufferView.parse ts = some p)
    (ok : BufferView.approved typed p = true) (strict : Bool) :
    Verified typed strict (script strict raw) :=
  verified_iff.mpr (BufferView.verified bind comment tokens parsed ok strict)

end JsProof.Test262.BufferViewComposition
