import Test262FunctionNameAssignmentSite

/-! An observation has its own projected store. Its creation id is 1.
The two writes to obj must coexist. The first property's old value
remains arbitrary when the second property is added. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

open TopLevel (Env)

def Local (name : String) (w : Bool) (v : V) :=
  let k := key name
  let blank := emptyGlobal.push k ⟨none,w⟩
  let ready := blank.push k ⟨some v,w⟩
  emptyGlobal.declare (.script false) k (if w then .mutable else .constant) = some blank ∧
  blank.initialize k v = some ready ∧ ready.read (.script false) k = some v

theorem local_init (name : String) (w : Bool) (v : V) : Local name w v := by
  unfold Local
  intro k blank ready
  refine ⟨?_,TopLevel.initialize_head ..,TopLevel.read_head ..⟩
  cases w <;> rfl

def Action : Site → V → Prop
  | .scriptVar,v => ∀ old, Changed old v
  | .withVar,v => Visible v
  | .self,v => ∀ rhs, Dual v rhs
  | .rhs,v => ∀ self, Dual self v
  | .lexicalShadow,v => Local "param1" true v ∧ Scoped v
  | .nested,v => Local "nextedLexical1" true v ∧ Scoped v
  | .outerParam,v | .outerLexical,v => Scoped v
  | .prop,v => member "prop" [] v
  | .literal,v => ∀ old, member "literal" [data (key "prop") old] v
  | .copy,v | .element,v => ReadBack v
  | .lexical,v => Local "lexical" true v
  | .constant,v => Local "constLexical" false v
  | _,v => Bound v

theorem acted (site : Site) (value : V) : Action site value := by
  cases site <;> first
    | exact fun old => changed old _
    | exact visible _
    | exact fun rhs => inner _ rhs
    | exact fun self => inner self _
    | exact ⟨local_init ..,shadow _⟩
    | exact shadow _
    | exact (own value .undef).1
    | exact fun old => (own old _).2
    | exact read_back _
    | exact local_init ..
    | exact bound _

end JsProof.Test262.FunctionNameAssignment
