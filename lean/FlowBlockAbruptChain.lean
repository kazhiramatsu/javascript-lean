import FlowBlockAbruptCatch
import FlowLexicalInitAccess
import FlowLinearIsolate

/-!
Concatenate successful tests at their actual log boundary. A failed
test throws the diagnostic with the completed prefix retained. Before
the list runs, a missing callee stops before any attempted call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockAbruptComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open ForOf.Lexical (Atom)
open Completions (Scalar)
open ReturnFlowComposition (follow follow_eq)
open TryFlowComposition (Implements protect protect_eq)
open BlockAbrupt (Body Log Test Entry)
variable {s t : Log} {b : Body} {v : Scalar} {ts ys : List Test} {p : BlockAbrupt.Program}

open BlockAbrupt (value history verified initial)
def chain : List Test → Work
  | [] => .done (.normal none)
  | test :: tail => follow (statement test.code test.wanted) (chain tail)

theorem chain_eq (ts) : Implements (chain ts) (BlockAbrupt.chain ts) := by
  induction ts with
  | nil => intro s;rfl
  | cons _ _ ih => exact follow_eq (statement_eq _ _) ih

theorem chain_iff {out} : Trace (chain ts) s (.normal out) t ↔
    verified ts = true ∧ out = value ts ∧ t = history ts s := by
  rw [Trace,trace_iff,chain_eq,BlockAbrupt.chain_iff]

theorem interrupted (bad : verified ts = false) (s) :
    ∃ log, Trace (chain ts) s (.thrown (.object 0)) (.failed :: log) := by
  obtain ⟨log,path⟩ := BlockAbrupt.interrupted bad s
  exact ⟨log,trace_iff.mpr ((chain_eq ts s).trans path)⟩

theorem joined (ts ys : List Test) (s : Log) :
    verified (ts ++ ys) = (verified ts && verified ys) ∧
    history (ts ++ ys) s = history ys (history ts s) := by
  induction ts generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons test tail ih =>
    rw [List.cons_append,verified,verified,history,history,(ih s).1,Bool.and_assoc]
    exact ⟨rfl,(ih _).2⟩

theorem append :
    Trace (chain (ts ++ ys)) s (.normal (value (ts ++ ys))) t ↔
      ∃ u, Trace (chain ts) s (.normal (value ts)) u ∧ Trace (chain ys) u (.normal (value ys)) t := by
  rw [chain_iff,(joined ts ys s).1,(joined ts ys s).2,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨first,second⟩,_,rfl⟩
    exact ⟨_,chain_iff.mpr ⟨first,rfl,rfl⟩,chain_iff.mpr ⟨second,rfl,rfl⟩⟩
  · rintro ⟨u,first,second⟩
    obtain ⟨before,_,rfl⟩ := chain_iff.mp first
    obtain ⟨after,_,rfl⟩ := chain_iff.mp second
    exact ⟨⟨before,after⟩,rfl,rfl⟩

def resolve (strict : Bool) := LexicalInitComposition.access strict [none,none] .read

theorem skipped (strict) (mem : LexicalInit.Store) {A : Type}
    (k : Objects.Value → Code LexicalInit.Store (Except LexicalInit.Fault A)) :
    Trace ((resolve strict).bind fun
      | .ok v => k v
      | .error fault => .done (.error fault)) mem (.error .unresolvable) mem := by
  have unbound : Trace (resolve strict) mem (.error .unresolvable) mem :=
    LexicalInitComposition.access_iff.mpr rfl
  exact bind_iff.mpr ⟨_,_,unbound,done_iff.mpr ⟨rfl,rfl⟩⟩

def start (strict enabled : Bool) (mem : LexicalInit.Store) : Code Log Unit :=
  if enabled then (isolate mem (resolve strict)).bind fun
    | (.error .unresolvable,_) => modify (Entry.reference :: ·)
    | _ => .blocked "expected an unresolvable callee"
  else .done ()

theorem start_trace (strict enabled mem s) :
    Trace (start strict enabled mem) s () (initial enabled s) := by
  cases enabled with
  | false => exact done_iff.mpr ⟨rfl,rfl⟩
  | true =>
    have unbound : Trace (resolve strict) mem (.error .unresolvable) mem :=
      LexicalInitComposition.access_iff.mpr rfl
    exact bind_iff.mpr ⟨(.error .unresolvable,mem),s,isolate_trace.mpr ⟨unbound,rfl⟩,
      trace_iff.mpr rfl⟩

end JsProof.Test262.BlockAbruptComposition
