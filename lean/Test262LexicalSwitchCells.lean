import Test262LexicalSwitchBlock

/-!
The fresh address stays inaccessible through the restored outer chain. Probe the escaped block binding only as a mathematical check, including rejected writes to a const and reads on an unselected path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalSwitch
open LexicalInit (Site Store Chain lookup access initialized)
open ForOf.Lexical (Atom)

theorem before (p : Program) (site : Site) (parent : Chain) (s : Store)
    (strict : Bool) (op : LexicalInit.Access) :
    access strict (p.scope site parent) op (p.start site s) =
      some (.error (.temporal site),p.start site s) :=
  LexicalInit.temporal (i := site) rfl (LexicalInit.reserved ..) strict op

theorem after_read (p : Program) (i : Site) (parent : Chain) (s : Store) (strict : Bool) :
    let t := after p i s
    access strict (p.scope i parent) .read t =
      some (if entered p then .ok p.decl.value else .error (.temporal i),t) := by
  unfold after
  cases entered p with
  | true => exact LexicalInit.ready (i := i) rfl (LexicalInit.own ..) strict
  | false => exact before p i parent s strict .read

theorem after_write (p : Program) (i : Site) (parent : Chain) (s : Store) (strict : Bool) (x : Atom) :
    let t := after p i s
    access strict (p.scope i parent) (.write x) t =
      if entered p then
        if p.decl.fixed then some (.error (.immutable i),t)
        else some (.ok x,initialized i false x t)
      else some (.error (.temporal i),t) := by
  unfold after
  cases entered p with
  | false => exact before p i parent s strict (.write x)
  | true =>
    cases fixed : p.decl.fixed with
    | true => exact LexicalInit.set_const (i := i) rfl (LexicalInit.own ..) strict x
    | false => exact LexicalInit.set_let (i := i) rfl (LexicalInit.own ..) strict x

theorem preserved (p : Program) (s : Store) {i j : Site} (different : i ≠ j) :
    LexicalInit.lookup j (after p i s) = LexicalInit.lookup j s := by
  unfold after
  cases entered p with
  | true => exact LexicalInit.outer_unchanged different _ _ _
  | false => exact LexicalInit.other (Ne.symm different) _ _

theorem carry (p : Program) (i : Site) (parent : Chain) (s : Store) (prior : Atom) :
    (run p i parent s).map (fun r => r.outcome.fill prior) = some (.normal (some .undef)) := by
  rw [run_exact]; rfl

structure Scenario (p : Program) (i : Site) (parent : Chain) (s : Store) : Prop where
  selectedBody : CaseBlock.Execution .undef (selector p.input) (body (p.scope i parent)) p.clauses
    (p.start i s) (.normal (some .undef),after p i s)
  restored : run p i parent s = some ⟨parent,after p i s,.normal (some .undef)⟩
  hidden : ∀ j, i ≠ j → LexicalInit.lookup j (after p i s) = LexicalInit.lookup j s
  temporal : ∀ strict op, access strict (p.scope i parent) op (p.start i s) =
    some (.error (.temporal i),p.start i s)
  value : ∀ strict, access strict (p.scope i parent) .read (after p i s) =
    some (if entered p then .ok p.decl.value else .error (.temporal i),after p i s)
  update : ∀ strict x, access strict (p.scope i parent) (.write x) (after p i s) =
    if entered p then
      if p.decl.fixed then some (.error (.immutable i),after p i s)
      else some (.ok x,initialized i false x (after p i s))
    else some (.error (.temporal i),after p i s)
  valueSlot : ∀ prior, (run p i parent s).map (fun r => r.outcome.fill prior) =
    some (.normal (some .undef))

theorem scenario (p i parent s) : Scenario p i parent s :=
  ⟨executed ..,run_exact ..,fun _ diff => preserved p s diff,before p i parent s,
    after_read p i parent s,after_write p i parent s,carry p i parent s⟩

def check (p : Program) :=
  p.decl.valid &&
  match run p 0 [] [] with
  | some ⟨[],_,.normal (some (.primitive .undef))⟩ => true
  | _ => false

def Observed (p : Program) :=
  p.decl.valid = true ∧ ∀ i parent s, Scenario p i parent s

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,run_exact,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,scenario p⟩,fun h => ⟨h.1,rfl⟩⟩

end JsProof.Test262.LexicalSwitch
