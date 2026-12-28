import Test262RegExpStatementRenderingEntry

/-! Parse the exact decoded eval string. Declaration instantiation
and statement evaluation are separate operations. PerformEval must
return the newly allocated object and preserve its heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatementRendering
open Objects
open Values (Text)
open RegExpFault (ascii exact_input)
open StringScripts (World)
open StringFlags (Realm)
open RegExpStatement (Form program state expression lead leading)
open RegExpContext (Literal)
open RegExpModifier (createRx Entered entered)
open EvalResult (Engine perform)
open RegExpStatementEval (site inherited)
open BlockAbrupt (present_wins)

def readScript (s : Text) : Option RegExpStatement.Program := do
  let cs ← ascii s
  let ts ← RegExpScan.scan 0 false [] cs.length cs
  RegExpStatement.parse ts

theorem exact_text (ok : readScript s = some p) :
    ∃ cs ts, cs.map Char.toNat = s ∧ RegExpScan.scan 0 false [] cs.length cs = some ts ∧
      RegExpStatement.parse ts = some p := by
  obtain ⟨cs,bytes,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,parsed⟩ := Assign.bind_some_iff.mp rest
  exact ⟨cs,ts,(exact_input bytes).1,tokens,parsed⟩

def engine : Engine RegExpStatement.Program World where
  parse := fun s => (readScript s).map (.body false)
  eval := fun _ strict p h => do
    let u ← prepare strict h p.first
    let (.normal (some value),t) ← program p u | none
    return (.normal value,t)

def call (strict : Bool) (p : RegExpStatement.Program) (h : World) := do
  let u ← prepare strict h p.first
  createRx ⟨state u p.first,{}⟩ p.literal

structure Performed (strict : Bool) (s : Text) (p : RegExpStatement.Program)
    (h : World) (q : Literal) (i : ObjectId) (r : Realm) : Prop where
  parsed : readScript s = some p
  steps : ∃ u, Prepared h strict p.first u ∧ Entered ⟨state u p.first,{}⟩ p.literal q i r ∧
    program p u = some (.normal (some (.object i)),r.heap)
  result : ∀ enabled, perform engine enabled (site strict) (.primitive (.text s)) h =
    some (.normal (.object i),r.heap) ↔ enabled = true

theorem performed (parsed : readScript s = some p) (ok : call strict p h = some (q,i,r)) :
    Performed strict s p h q i r := by
  obtain ⟨u,setup,new⟩ := Assign.bind_some_iff.mp ok
  have expr : expression p (state u p.first) = some (.normal (some (.object i)),r.heap) := by
    rw [expression,new];rfl
  have done := present_wins (leading p.first u) expr
  refine ⟨parsed,⟨u,prepared setup,entered new,done⟩,?_⟩
  have code : engine.parse s = some (.body false p) := by dsimp only [engine];rw [parsed];rfl
  have ran : engine.eval (site strict).direct ((site strict).strict false) p h =
      some (.normal (.object i),r.heap) := by
    dsimp only [engine]
    rw [inherited,setup]
    dsimp only [Bind.bind,Option.bind]
    rw [program,done];rfl
  intro enabled
  cases enabled with
  | true => exact ⟨fun _ => rfl,fun _ => EvalResult.completed code ran⟩
  | false =>
    rw [EvalResult.disabled _ _ _ (text := s) rfl]
    constructor <;> intro bad <;> cases bad

end JsProof.Test262.RegExpStatementRendering
