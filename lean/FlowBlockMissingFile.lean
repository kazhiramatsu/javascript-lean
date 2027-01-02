import FlowBlockMissingArgument

/-!
A run takes an arbitrary continuation for the skipped suffix. The
outer scope is restored after the inner catch and the last assertion
reads the resulting global property. A mismatch at the earlier
comparison prevents this run from completing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockMissingComposition
open Flow.Linear
open GeneratorMeta (V key num flag)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store unique)
open BlockBindings (restore catcher initial)
open BlockBindingsComposition (load load_eq run run_iff checkValue checkValue_eq catchEntry)
open BlockMissing (Frame enter escaped checked probe errorAt protectedBlock pending finalState)
open EvalStrictness (ctor proto errorObject)
variable {s t u : Frame} {p : BlockMissing.Program} {strict : Bool} {v : V}

open BlockMissing (lex parse check)

def finish (strict : Bool) : Code Frame Unit :=
  (modify (restore (enter strict))).bind fun _ => .read fun s =>
    fetch (AnnexEval.own s.env.realm.globals "caught") fun actual =>
      require (actual = flag true) (.done ())

def execute (strict : Bool) (p : BlockMissing.Program) (k : Tail) : Code Frame Unit :=
  (first p).bind fun _ => (recover strict k).bind fun _ => finish strict

theorem execute_iff {k : Tail} : Trace (execute strict p k) (initial strict) () t ↔
    num p.raised = num p.expected ∧ t = finalState strict p := by
  have rest : Trace ((recover strict k).bind fun _ => finish strict) (checked strict p)
      () (finalState strict p) := by
    refine then_iff.mpr ⟨_,recovered strict p k,?_⟩
    rw [Trace,store_trace,finish,store_prefix (modify_eq ..),store_read]
    rfl
  rw [execute,then_iff]
  constructor
  · rintro ⟨m,before,after⟩
    obtain ⟨same,rfl⟩ := first_iff.mp before
    exact ⟨same,(unique after rest).2⟩
  · rintro ⟨same,rfl⟩
    exact ⟨_,first_iff.mpr ⟨same,rfl⟩,rest⟩

def Observed (strict : Bool) (p : BlockMissing.Program) :=
  ∀ k, Trace (execute strict p k) (initial strict) () (finalState strict p)

theorem check_iff : check p = true ↔ Observed strict p := by
  constructor
  · intro ok k; exact execute_iff.mpr ⟨of_decide_eq_true ok,rfl⟩
  · intro ok
    exact decide_eq_true (execute_iff.mp (ok fun _ => .blocked "unreachable")).1

theorem observed_iff : Observed strict p ↔ BlockMissing.Trace strict p :=
  check_iff.symm.trans (BlockMissing.check_iff strict p)

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_iff {src} : Pass strict src ↔ BlockMissing.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,ok⟩;exact ⟨ts,p,input,parsed,observed_iff.mp ok⟩
  · rintro ⟨ts,p,input,parsed,ok⟩;exact ⟨ts,p,input,parsed,observed_iff.mpr ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  BlockMissing.replay (pass_iff.mp ok)

end JsProof.Test262.BlockMissingComposition
