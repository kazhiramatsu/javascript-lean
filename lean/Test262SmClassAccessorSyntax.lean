import Test262SmClassAccessorSyntaxRead

/-!
A failed parse in a direct eval throws in its caller's realm. The two harness checks allocate distinct SyntaxErrors and preserve all earlier cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassAccessorSyntax
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open GeneratorMeta (unpack repack guarded)

def approved (p : Program) :=
  (check .getter p.getter == some true) && (check .setter p.setter == some true)

structure Runs (p : Program) : Prop where
  first : Rejected .getter p.getter
  second : Rejected .setter p.setter
  thrown : ∀ {h}, Ready h →
    Checked .syntax h (next .syntax h) ∧
    Checked .syntax (next .syntax h) (next .syntax (next .syntax h))

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨check_iff.mp (eq_of_beq a),check_iff.mp (eq_of_beq b),
      fun ready => ⟨ready.checked _,(ready.after _).checked _⟩⟩
  · intro ok
    unfold approved
    rw [check_iff.mpr ok.first,check_iff.mpr ok.second]
    rfl

theorem Runs.effects {p} (ok : Runs p) {h} (ready : Ready h) :
    ∃ t : World, t.nodes.length = h.nodes.length + 2 ∧ t.extra = h.extra ∧
      (∀ i o, h.node i = some o → t.node i = some o) ∧
      t.node h.nodes.length = some SmIntrinsicError.Kind.syntax.object ∧
      t.node (h.nodes.length+1) = some SmIntrinsicError.Kind.syntax.object := by
  obtain ⟨first,second⟩ := ok.thrown ready
  obtain ⟨x,a,b⟩ := first.effects
  obtain ⟨y,c,d⟩ := second.effects
  refine ⟨next .syntax (next .syntax h),?_,c.trans a,fun i o e => d i o (b i o e),
    d _ _ first.added,?_⟩
  · rw [y,x]
  · rw [← x]
    exact second.added

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassAccessorSyntax
