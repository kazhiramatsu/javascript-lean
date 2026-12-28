import Test262RegExpStatement
import Test262RegExpQuoteOrigin
import Test262EvalResultTransfer

/-! Direct eval in an ordinary Script. The input is the exact decoded
string value. Both caller modes inherit strictness, and the inner body
contains neither a directive nor a declaration. Refusal of the string
compilation request is distinct from a successful normal completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatementEval
open Objects
open Values (Text)
open RegExpFault (ascii exact_input)
open StringScripts (World)
open StringFlags (Realm)
open EvalResult (Engine Site Decoded perform)
open RegExpStatement (Form)

def closed : Form → Bool
  | .block | .label .. => true
  | _ => false

def readScript (s : Text) : Option RegExpStatement.Program := do
  let cs ← ascii s
  let ts ← RegExpScan.scan 0 false [] cs.length cs
  let p ← RegExpStatement.parse ts
  if closed p.first then return p else none

theorem exact_text (ok : readScript s = some p) :
    ∃ cs ts, cs.map Char.toNat = s ∧ RegExpScan.scan 0 false [] cs.length cs = some ts ∧
      RegExpStatement.parse ts = some p ∧ closed p.first = true := by
  obtain ⟨cs,bytes,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,parsed,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next valid =>
    cases last
    exact ⟨cs,ts,(exact_input bytes).1,tokens,parsed,valid⟩
  next => cases last

def engine : Engine RegExpStatement.Program World where
  parse := fun s => (readScript s).map (.body false)
  eval := fun _ _ p h => do
    let (.normal (some value),t) ← RegExpStatement.program p h | none
    return (.normal value,t)

def site (strict : Bool) : Site := ⟨strict,true⟩

theorem inherited (strict : Bool) : (site strict).strict false = strict := by cases strict <;> rfl

theorem no_declarations (valid : closed f = true)
    (ready : RegExpStatement.Prepared h f u) : u = h := by
  cases ready <;> first | rfl | cases valid

def Performed (s : Text) (h : World) (i : ObjectId) (r : Realm) :=
  ∃ p, readScript s = some p ∧ RegExpStatement.Evaluated h p i r ∧
    ∀ strict enabled, perform engine enabled (site strict) (.primitive (.text s)) h =
      some (.normal (.object i),r.heap) ↔ enabled = true

def call (s : Text) (h : World) := do RegExpStatement.run h (← readScript s)

theorem performed (ok : call s h = some (i,r)) : Performed s h i r := by
  obtain ⟨p,parsed,result⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,_,_,_,closedBody⟩ := exact_text parsed
  have done := RegExpStatement.evaluated result
  refine ⟨p,parsed,done,fun strict enabled => ?_⟩
  obtain ⟨u,q,ready,_,inner,_⟩ := done
  have same := no_declarations closedBody ready
  subst u
  have code : engine.parse s = some (.body false p) := by dsimp only [engine];rw [parsed];rfl
  have ran : engine.eval (site strict).direct ((site strict).strict false) p h =
      some (.normal (.object i),r.heap) := by
    dsimp only [engine]
    rw [inner];rfl
  cases enabled with
  | true => exact ⟨fun _ => rfl,fun _ => EvalResult.completed code ran⟩
  | false =>
    rw [EvalResult.disabled _ _ _ (text := s) rfl]
    constructor <;> intro bad <;> cases bad

end JsProof.Test262.RegExpStatementEval
