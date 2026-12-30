import Test262CallerPolicyExact
import Test262Source

/-!
A Script proof records both outcomes. Passing under the active policy alone is classified separately from passing with the standard thrower.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

theorem requirement (p : Form) : p.mode.needsExtension = p.legacy := by
  cases p with
  | wrapper v | through v => cases v <;> rfl
  | alternate h => cases h <;> rfl
  | _ => rfl

def approved (mode : Mode) (p : Program) : Bool :=
  decide (p.form.mode = mode) && p.compiles

structure Effects (mode : Mode) (p : Program) : Prop where
  same : p.form.mode = mode
  admits : p.compiles = true
  interiorOK : Embedded p.form.code p.form.kind p.source
  path : transfer p.form
  inherited : (child p.form).own (FunctionAccess.property .caller) = none ∧
    (child p.form).prototype = some 1
  blocked : Conceals .thrower
  censored : Conceals .active
  standard : Execution .thrower p.form (.script (plainResult p.form))
  extension : Execution .active p.form (.script (.normal (activeResult p.form)))
  boundary : (∃ v, Execution .thrower p.form (.script (.normal v))) ↔
    mode.needsExtension = false

theorem accepted {mode : Mode} {p : Program} :
    approved mode p = true ↔ Effects mode p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,allowed⟩
    refine ⟨rfl,allowed,embedded allowed,transferred _,no_own _,strict_hidden _,
      strict_hidden _,standard_result _,active_result _,?_⟩
    rw [requirement]
    exact difference _
  · intro e
    exact ⟨e.same,e.admits⟩

theorem Effects.standard_refutes {mode : Mode} {p : Program} (ok : Effects mode p)
    (needed : mode.needsExtension = true) :
    Execution .thrower p.form (.script .typeError) ∧
      (∀ v, ¬Execution .thrower p.form (.script (.normal v))) := by
  rw [← ok.same,requirement] at needed
  have std := ok.standard
  rw [plainResult,needed] at std
  exact ⟨std,fun v run => by cases needed.symm.trans ((difference _).mp ⟨v,run⟩)⟩

theorem Effects.both {mode : Mode} {p : Program} (ok : Effects mode p)
    (free : mode.needsExtension = false) :
    Execution .thrower p.form (.script (.normal (.primitive .undef))) ∧
      Execution .active p.form (.script (.normal (.primitive .undef))) := by
  rw [← ok.same,requirement] at free
  have std := ok.standard
  rw [plainResult,free] at std
  have fixed : activeResult p.form = .primitive .undef := by
    cases hp : p.form <;> first | rfl | rw [hp] at free; cases free
  exact ⟨std,fixed ▸ ok.extension⟩

def Pass (mode : Mode) (effective : String) : Prop :=
  ∃ ts p, LexedWith lex mode.strictScript effective ts ∧
    parse ts = some p ∧ Effects mode p

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) :
    Pass mode (script mode.strictScript raw) :=
  ⟨_,_,lexedWith lex bind comment tokens mode.strictScript,parsed,accepted.mp ok⟩

theorem Pass.replay {mode : Mode} {src : String} (ok : Pass mode src) :
    ∃ ts p, LexedWith lex mode.strictScript src ts ∧
      parse ts = some p ∧ approved mode p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,accepted.mpr e⟩

end JsProof.Test262.CallerPolicy
