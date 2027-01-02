import FlowErrorSequenceAbrupt

/-!
Plain and compareArray scripts use distinct helper gates. The same
message, option and continuation plans justify every successful and
exceptional constructor in the accepted source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorSequenceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCauseComposition (Ports Models next_eq)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (V causeKey)
open ErrorSequence (Labels Event Store realm ops access onRead before initialAgg)
open GlobalVisibility (varKey)
open ErrorRender (text)
open Objects.ErrorText (messageKey)
variable {h t : Store} {i j : ObjectId} {v : V} {k : Key} {s : Labels}
  {msg options : V} {c : Objects.Completion V}
  {post : Tail Log} {finish : ErrorSequence.Finish Log}

open ErrorSequence (lex parse valid approved)
variable {p : ErrorSequence.Program} {helper : Bool}

def Runs : ErrorSequence.Program → Prop
  | .options labels => valid labels = true ∧ Both labels
  | .ordered labels expected =>
    valid labels = true ∧ InOrder labels ∧ expected = [labels.first,labels.second]
  | .symbols a b => (a = false ∧ b = false) ∧ ∀ iter, SymbolFailure iter
  | .hooks labels a b d =>
    valid labels = true ∧ (a = true ∧ b = true ∧ d = true) ∧ HookFailures labels

theorem runs_iff : Runs p ↔ ErrorSequence.Runs p := by
  cases p with
  | options => exact and_congr Iff.rfl both_iff
  | ordered => exact and_congr Iff.rfl (and_congr order_iff Iff.rfl)
  | symbols => exact and_congr Iff.rfl all_symbols
  | hooks => exact and_congr Iff.rfl (and_congr Iff.rfl hooks_iff)

def Observed (helper : Bool) (p : ErrorSequence.Program) := p.array = helper ∧ Runs p

theorem observed_iff : Observed helper p ↔ ErrorSequence.Observed helper p :=
  and_congr Iff.rfl runs_iff

theorem approved_iff : approved helper p = true ↔ Observed helper p :=
  ErrorSequence.approved_iff.trans observed_iff.symm

def Pass (helper : Bool) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed helper p

theorem pass_iff {strict src} : Pass helper strict src ↔ ErrorSequence.Pass helper strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true :=
  ErrorSequence.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.ErrorSequenceComposition
