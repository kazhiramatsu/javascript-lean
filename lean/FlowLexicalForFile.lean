import FlowLexicalForLink
import Test262LexicalFor

/-!
Both source loops form one trace. The produced history includes every
closure stored by the last false test, even when the verification loop
only inspects the first n slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ClassicForComposition (Execution Models Actions)
open LexicalFor (Local Phase Ref capture push origin flag final pushed)
variable {phase : LexicalFor.Phase} {n k offset : Nat}
open LexicalFor (Expect array pick series reference accepts valid)
open ForOf.Sparse (calls realm receiver)
variable {p : LexicalFor.Program} {s : Local} {e : Expect} {right : Bool}
open ClassicForComposition (execution_iff)
open LexicalFor (finished failure)
variable {w : JumpLet.Frame}
open ClassicForComposition (heads heads_iff)
variable {last : ForOf.Scalar} {r : ClassicFor.Final JumpLet.Frame} {u t : LexicalFor.State}


open LexicalFor (lex parse check)
variable {strict : Bool} {src : String}


open LexicalFor (size siteAt valueAt answers forecast)

def Stored (phase : LexicalFor.Phase) (n offset : Nat) :=
  let s := series phase n offset
  s.saved.length = size phase n ∧ answers s = forecast phase offset n 0 ∧
    ∀ k, k < size phase n → ∃ f, pick s.saved k = some f ∧ f.id = siteAt phase k ∧
      Trace (LexicalMemory.invoke f.fn) s.current.cell.memory
        (.normal (ForOf.Lexical.num (valueAt phase offset k))) s.current.cell.memory

theorem stored_iff : Stored phase n offset ↔ LexicalFor.Stored phase n offset :=
  and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl
    (exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (LexicalMemory.invoke_iff.trans (and_iff_left rfl))))))

structure Observed (p : LexicalFor.Program) : Prop where
  exact : valid p = true
  linked : ∃ last, Trace (run p (p.n+1)) (LexicalFor.start p.other)
    (result last (finished p.n)) (producedState p)
  first : Stored p.phase p.n 0
  second : ∀ offset e, p.second = some (offset,e) → Stored p.phase p.n offset
  checked : ∀ i, i < p.n → Checked p i

theorem observed_iff : Observed p ↔ LexicalFor.Observed p := by
  constructor
  · intro observation
    obtain ⟨last,run⟩ := observation.linked
    obtain ⟨first,second⟩ := run_iff.mp run
    exact ⟨observation.exact,⟨last,(execution_iff (producer_models _ _)).mp first⟩,
      stored_iff.mp observation.first,fun i e h => stored_iff.mp (observation.second i e h),
      fun i lt => checked_iff.mp (observation.checked i lt),
      (execution_iff (consumer_models observation.exact)).mp second⟩
  · intro observation
    obtain ⟨last,first⟩ := observation.producer
    exact ⟨observation.exact,⟨last,run_iff.mpr ⟨(execution_iff (producer_models _ _)).mpr first,
      (execution_iff (consumer_models observation.exact)).mpr observation.client⟩⟩,
      stored_iff.mpr observation.first,fun i e h => stored_iff.mpr (observation.second i e h),
      fun i lt => checked_iff.mpr (observation.checked i lt)⟩

theorem check_iff : check p = true ↔ Observed p := LexicalFor.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalFor.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalFor.replay (pass_iff.mp h)

end JsProof.Test262.LexicalForComposition
