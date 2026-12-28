import Test262LexicalInitAccess
import Test262TrySwitchDispatch
import Test262Assert

/-!
One declaration is reserved before selection and installed only when its clause runs. The declaration produces an empty slot. CaseBlockEvaluation supplies a present undefined and restores the enclosing environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalSwitch
open LexicalInit (Site Store Chain bind reserve initialized install lookup)
open ForOf.Lexical (Atom num)
open CaseBlock (Execution Selected Falls)
open AsyncNamedScope (get)

structure Decl where
  fixed : Bool
  literal : Option Nat
  deriving Lean.ToExpr

def Decl.valid (d : Decl) := !d.fixed || d.literal.isSome

def Decl.value (d : Decl) : Atom :=
  match d.literal with
  | some n => num n
  | none => .undef

structure Program where
  input : Bool
  label : Option Bool
  decl : Decl
  deriving Lean.ToExpr

def Program.start (p : Program) (i : Site) (s : Store) := reserve i p.decl.fixed s
def Program.scope (p : Program) (i : Site) (env : Chain) := bind i p.decl.fixed env
def Program.clauses (p : Program) : List (CaseBlock.Clause Bool Decl) := [(p.label,p.decl)]

def selected (input b : Bool) := Harness.strict (.flag b) (.flag input)

def selector (input : Bool) : CaseBlock.Selector Store Bool Atom :=
  fun b s => some (.ok (selected input b),s)

def body (env : Chain) (decl : Decl) : TryFlow.Action Store Atom := fun s => do
  let site ← get env
  let result ← install site decl.value s
  pure (.normal none,result)

def entered (p : Program) : Bool :=
  match p.label with
  | none => true
  | some b => selected p.input b

def after (p : Program) (i : Site) (s : Store) : Store :=
  if entered p then initialized i p.decl.fixed p.decl.value (p.start i s)
  else p.start i s

theorem declaration (p : Program) (i : Site) (env : Chain) (s : Store) :
    body (p.scope i env) p.decl (p.start i s) =
      some (.normal none,initialized i p.decl.fixed p.decl.value (p.start i s)) := by
  have site : get (p.scope i env) = some i := rfl
  exact GeneratorMeta.repack site
    (GeneratorMeta.repack (LexicalInit.once i p.decl.fixed p.decl.value p.decl.value s).1 rfl)

theorem selected_iff (x y : Bool) : selected x y = true ↔ x = y := by
  cases x <;> cases y <;> decide

theorem dispatch (p : Program) (s : Store) :
    Selected (selector p.input) p.clauses [] s (.ok (if entered p then p.clauses else []),s) := by
  obtain ⟨input,label,d⟩ := p
  cases label with
  | none => exact .defer .exhausted
  | some b =>
    change Selected (selector input) [(some b,d)] [] s
      (.ok (if selected input b then [(some b,d)] else []),s)
    cases hit : selected input b with
    | true => exact .matched (by rw [selector,hit])
    | false => exact .miss (by rw [selector,hit]) .exhausted

theorem executed (p : Program) (i : Site) (parent : Chain) (s : Store) :
    Execution .undef (selector p.input) (body (p.scope i parent)) p.clauses (p.start i s)
      (.normal (some .undef),after p i s) := by
  refine .start (dispatch p _) ?_
  unfold after
  cases hit : entered p with
  | false => exact .complete
  | true => exact .forward (declaration p i parent s) .complete

structure Result where
  env : Chain
  state : Store
  outcome : TryFlow.Result Atom

def run (p : Program) (i : Site) (parent : Chain) (s : Store) : Option Result := do
  let (out,t) ← CaseBlock.run .undef (selector p.input) (body (p.scope i parent))
    p.clauses (p.start i s)
  pure ⟨parent,t,out⟩

theorem run_exact (p : Program) (i : Site) (parent : Chain) (s : Store) :
    run p i parent s = some ⟨parent,after p i s,.normal (some .undef)⟩ :=
  GeneratorMeta.repack (CaseBlock.run_iff.mpr (executed p i parent s)) rfl

end JsProof.Test262.LexicalSwitch
