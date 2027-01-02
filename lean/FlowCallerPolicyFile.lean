import FlowCallerPolicyRun

/-!
A file fixes one parsed program and requires its VM results under
both policies. The legacy classification requires the extension.
Successful execution under that policy alone cannot imply success
with the ordinary thrower. Both observations retain the same lexical
check of any embedded source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

open CallerPolicy (lex parse approved)

structure Effects (mode : Mode) (script : CallerPolicy.Program) : Prop where
  same : script.form.mode = mode
  admits : script.compiles = true
  standard : Executes .thrower script.form (.script (plainResult script.form))
  extension : Executes .active script.form (.script (.normal (activeResult script.form)))

theorem accepted : approved m p = true ↔ Effects m p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨same,allowed⟩
    exact ⟨same,allowed,execution_iff.mpr (CallerPolicy.standard_result _),
      execution_iff.mpr (CallerPolicy.active_result _)⟩
  · intro ok; exact ⟨ok.same,ok.admits⟩

theorem effects_iff : Effects m p ↔ CallerPolicy.Effects m p :=
  accepted.symm.trans CallerPolicy.accepted

theorem Effects.boundary (ok : Effects m p) :
    (∃ v, Executes .thrower p.form (.script (.normal v))) ↔ m.needsExtension = false := by
  rw [← ok.same,CallerPolicy.requirement,← CallerPolicy.difference]
  exact exists_congr fun _ => execution_iff

theorem Effects.standard_refutes (ok : Effects m p) (needed : m.needsExtension = true) :
    Executes .thrower p.form (.script .typeError) ∧
      (∀ v, ¬Executes .thrower p.form (.script (.normal v))) := by
  have reject := ok.standard
  rw [← ok.same,CallerPolicy.requirement] at needed
  rw [plainResult,needed] at reject
  exact ⟨reject,fun v trace => by
    cases needed.symm.trans (CallerPolicy.difference _ |>.mp ⟨v,execution_iff.mp trace⟩)⟩

theorem Effects.both (ok : Effects m p) (free : m.needsExtension = false) :
    Executes .thrower p.form (.script (.normal (.primitive .undef))) ∧
      Executes .active p.form (.script (.normal (.primitive .undef))) := by
  obtain ⟨a,b⟩ := (effects_iff.mp ok).both free
  exact ⟨execution_iff.mpr a,execution_iff.mpr b⟩

def Pass (mode : Mode) (effective : String) : Prop :=
  ∃ ts script, LexedWith lex mode.strictScript effective ts ∧
    parse ts = some script ∧ Effects mode script

theorem pass_iff {src : String} : Pass m src ↔ CallerPolicy.Pass m src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => effects_iff

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) :
    Pass mode (script mode.strictScript raw) :=
  ⟨_,_,lexedWith lex bind comment tokens mode.strictScript,parsed,accepted.mp ok⟩

theorem Pass.replay {src : String} (ok : Pass m src) :
    ∃ ts p, LexedWith lex m.strictScript src ts ∧
      parse ts = some p ∧ approved m p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,accepted.mpr e⟩

end JsProof.Test262.CallerPolicyComposition
