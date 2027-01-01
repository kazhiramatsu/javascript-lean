import FlowConstructorCheckSequence

/-!
A successful run can be replayed at any time and cursor value. Its
final cursor is the initial value plus the identity count computed
from the source arguments. The library parameter is unchanged, so
standard and Annex B method tables remain distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

variable {library : Library} {xs : List Statement} {strict : Bool}

def File (library : Library) (xs : List Statement) : Prop :=
  ∀ now n, Trace (compile library now xs) n () (n + consumed xs)

theorem replay_file (run : Trace (compile library now xs) n () m) : File library xs := by
  cases xs with
  | nil => cases trace_iff.mp run
  | cons head rest =>
    cases head with
    | attempt => cases trace_iff.mp run
    | probe =>
      obtain ⟨probeOK,needed,attempts⟩ := compile_trace.mp run
      intro time start
      rw [consumed]
      exact compile_trace.mpr ⟨probeOK,needed,
        trials_trace.mp (replay (time := time) (trials_trace.mpr attempts) start)⟩

theorem file_iff : File library xs ↔ Completes library xs := by
  constructor
  · intro ok
    cases xs with
    | nil => cases trace_iff.mp (ok .posZero 0)
    | cons head rest =>
      cases head with
      | attempt => cases trace_iff.mp (ok .posZero 0)
      | probe =>
        obtain ⟨passed,needed,_⟩ := compile_trace.mp (ok .posZero 0)
        exact .script passed needed (fun time start =>
          ⟨_,(compile_trace.mp (ok time start)).2.2⟩)
  · intro complete
    cases complete with
    | script passed needed attempts =>
      intro time start
      obtain ⟨_,steps⟩ := attempts time start
      rw [consumed,← effects steps]
      exact compile_trace.mpr ⟨passed,needed,steps⟩

theorem check_iff : check library xs = true ↔ File library xs :=
  (completes_iff library xs).trans file_iff.symm

theorem execution_iff :
    Trace (compile library now xs) n () m ↔ check library xs = true ∧ m = n + consumed xs :=
  ⟨fun run => ⟨check_iff.mpr (replay_file run),compile_effects run⟩,
   fun ⟨accepted,eq⟩ => by rw [eq]; exact check_iff.mp accepted now n⟩

theorem append_iff {next : Code A} {out : A} :
    Trace (seq (compile library now xs) next) n out m ↔
      File library xs ∧ Trace next (n+consumed xs) out m := by
  rw [seq,bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,run,tail⟩
    rw [compile_effects run] at tail
    exact ⟨replay_file run,tail⟩
  · rintro ⟨ok,tail⟩
    exact ⟨_,_,ok now n,tail⟩

def Pass (library : Library) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Arrow.Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ File library ss

theorem pass_iff {effective : String} :
    Pass library strict effective ↔ Constructors.Pass library strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass (library : Library) {src header body : String} {ts : Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check library ss = true) (strict : Bool) :
    Pass library strict (script strict src) :=
  ⟨ts,ss,Arrow.lexed bind comment tokens strict,parsed,nonempty,check_iff.mp ok⟩

end JsProof.Test262.ConstructorCheck
