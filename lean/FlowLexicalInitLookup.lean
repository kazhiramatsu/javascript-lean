import FlowAnnexEvalCells
import Test262LexicalInitAccess

/-!
A projected lexical name is resolved before its value is requested.
The chain keeps the skipped records, the store keeps earlier versions.
The first occupied frame and newest version determine the binding.
Assignment unwinds every skipped record and never reaches a shadowed one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}


open AsyncNamedScope (Environment)
variable {A W : Type}

def resolve : Environment A → Code W (Option A)
  | [] => .done none
  | none :: tail => .read fun _ => resolve tail
  | some c :: _ => .done (some c.value)

theorem resolve_eq (env : Environment A) (s : W) :
    effect (resolve env) s = some (AsyncNamedScope.get env,s) := by
  induction env with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | none => exact ih
    | some => rfl

def assign (strict : Bool) (rhs : A) : Environment A → Code W (AsyncNamedScope.Effect × Environment A)
  | [] => .blocked "missing declarative binding"
  | none :: tail =>
    (assign strict rhs tail).bind fun result => .done (result.1,none :: result.2)
  | some c :: tail =>
    if c.writable then .done (.changed,some {c with value := rhs} :: tail)
    else if c.strictBinding || strict then .done (.typeError,some c :: tail)
    else .done (.ignored,some c :: tail)

theorem assign_eq (strict : Bool) (rhs : A) (env : Environment A) (s : W) :
    effect (assign strict rhs env) s = (AsyncNamedScope.assign strict rhs env).map fun r => (r,s) := by
  induction env with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none =>
      rw [assign,sequence,ih,AsyncNamedScope.assign]
      cases AsyncNamedScope.assign strict rhs tail <;> rfl
    | some c =>
      rw [assign,AsyncNamedScope.assign]
      cases c.writable <;> cases (c.strictBinding || strict) <;> rfl

def version (i : Site) : Store → Code W (Option LexicalInit.Binding)
  | [] => .done none
  | (j,b) :: tail =>
    .read fun _ => if j = i then .done (some b) else version i tail

theorem version_eq (i : Site) (s : Store) (w : W) :
    effect (version i s) w = some (LexicalInit.lookup i s,w) := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j,b⟩ := p
    rw [version,effect,LexicalInit.lookup]
    by_cases same : j = i
    · rw [ite_eq_left same,ite_eq_left same];rfl
    · rw [ite_eq_right same,ite_eq_right same];exact ih

def cell (i : Site) : Code Store (Option LexicalInit.Binding) :=
  .read fun s => version i s

theorem cell_eq (i : Site) (s : Store) :
    effect (cell i) s = some (LexicalInit.lookup i s,s) := version_eq ..

def reserve (i : Site) (fixed : Bool) := modify (LexicalInit.reserve i fixed)

def install (i : Site) (v : V) : Code Store Unit :=
  (cell i).bind fun
    | some ⟨fixed,.tdz⟩ => modify (LexicalInit.initialized i fixed v)
    | _ => .blocked "binding absent or already initialized"

theorem install_eq (i : Site) (v : V) (s : Store) :
    store (install i v) s = LexicalInit.install i v s := by
  rw [install,store_bind,cell_eq,LexicalInit.install]
  cases LexicalInit.lookup i s with
  | none => rfl
  | some b =>
    obtain ⟨fixed,slot⟩ := b
    cases slot <;> rfl

theorem once (k : Site) (fixed : Bool) (v w : V) (s : Store) :
    let before := LexicalInit.reserve k fixed s
    let after := LexicalInit.initialized k fixed v before
    Trace (reserve k fixed) s () before ∧ Trace (install k v) before () after ∧
      ∀ t, ¬Trace (install k w) after () t := by
  obtain ⟨first,second⟩ := LexicalInit.once k fixed v w s
  refine ⟨trace_iff.mpr rfl,store_trace.mpr ((install_eq ..).trans first),?_⟩
  intro t hit
  rw [Trace,store_trace,install_eq,second] at hit
  cases hit

end JsProof.Test262.LexicalInitComposition
