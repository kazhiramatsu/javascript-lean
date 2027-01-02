import FlowLexicalDynamicSetup

/-!
Script entry points. A mapped arguments frame is created only on the
call path. The constructor-only path returns the created function, while
an eval alias has to yield the actual intrinsic before parsing its body.
Final observations are assembled from the live frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}
open LexicalDynamic (Generated callable)
open ReturnFlowComposition (invoke invoke_eq)
variable {fn : Generated} {answer : Except V V}
open LexicalDynamic (Mode Observation family required allowed)
variable {p : LexicalDynamic.Program} {r : Observation} {mode : Mode}


def finish (v : V) (fn : Option Object) (checks : Nat) : Code Frame Observation :=
  .read fun s => .done ⟨v,s,fn,checks⟩

def prepare (code : Code Object Unit) (next : Code Frame Observation) :=
  (setup code).bind fun _ => next

theorem prepare_eq (code : Code Object Unit) (next : Code Frame Observation) :
    effect (prepare code next) realm =
      (store code freshRealm >>= fun g => effect next ⟨g,none⟩) := by
  rw [prepare,sequence,store_effect,setup_eq]
  cases store code freshRealm <;> rfl

def expression (caller : Bool) (a : Statement) :=
  (perform false caller ⟨false,a⟩).bind fun
  | .normal v => finish v none 0
  | .syntaxError => .blocked "unexpected syntax error"

def caught (caller : Bool) (x : Restricted) :=
  (perform false caller ⟨true,.bare x⟩).bind fun
  | .syntaxError => finish .undef none 1
  | .normal _ => .blocked "missing syntax error"

def call (body : Code Frame (TryFlow.Result V)) (fn : Object) : Code Frame Observation :=
  .read fun s => .write {s with arguments := some mapped} <|
    (invoke .undef body).bind fun
    | .ok v => finish v (some fn) 0
    | .error _ => .blocked "unhandled call failure"

def run (caller : Bool) : LexicalDynamic.Program → Code Frame Observation
  | .indirect a => prepare (alias "s") (expression caller a)
  | .caught x => prepare (alias "indirectEval") (caught caller x)
  | .createdOnly x => (make caller ⟨false,.bare x⟩).bind fun f =>
      finish created (some f.metadata) 0
  | .called x n => (make caller ⟨false,.assign x n⟩).bind fun f =>
      prepare (install "f" created) (call (generated f.body.statement) f.metadata)
  | .direct => prepare (install "testcase" created)
      (call (directBody caller ⟨false,.bare .arguments⟩) (callable "testcase"))
  | .hoisted x => insist (!caller) <|
      (bindVar x false).bind fun _ => finish .undef none 0
  | .ordinary => insist (!caller) <|
      prepare (install "f" created) (finish .undef (some (callable "f")) 0)

def pair (r : Observation) := (r,r.state)

theorem call_eq (fn : Object) (g : Object) {code : Code Frame (TryFlow.Result V)}
    {body : TryFlow.Action Frame V} (law : ∀ s, effect code s = body s) :
    effect (call code fn) ⟨g,none⟩ =
      (do
        let (.ok v,t) ← ReturnFlow.invoke .undef body ⟨g,some mapped⟩ | none
        pure ⟨v,t,some fn,0⟩ : Option Observation).map pair := by
  rw [call,effect,effect,sequence,invoke_eq law]
  dsimp only
  cases ReturnFlow.invoke .undef body ⟨g,some mapped⟩ with
  | none => rfl
  | some out => rcases out with ⟨r,t⟩; cases r <;> rfl

theorem prepared {code : Code Object Unit} {next : Code Frame Observation}
    {result : Object → Option Observation}
    (law : ∀ g, effect next ⟨g,none⟩ = (result g).map pair) :
    effect (prepare code next) realm = (store code freshRealm >>= result).map pair := by
  rw [prepare_eq]
  cases store code freshRealm with
  | none => rfl
  | some g => exact law g

theorem expression_eq (caller : Bool) (a : Statement) (g : Object) :
    effect (expression caller a) ⟨g,none⟩ =
      (do
        let (.normal v,t) ← LexicalDynamic.perform false caller ⟨false,a⟩ ⟨g,none⟩ | none
        pure ⟨v,t,none,0⟩ : Option Observation).map pair := by
  rw [expression,sequence,perform_eq]
  cases LexicalDynamic.perform false caller ⟨false,a⟩ ⟨g,none⟩ with
  | none => rfl
  | some out => rcases out with ⟨r,t⟩; cases r <;> rfl

theorem caught_eq (caller : Bool) (x : Restricted) (g : Object) :
    effect (caught caller x) ⟨g,none⟩ =
      (do
        let (.syntaxError,t) ← LexicalDynamic.perform false caller ⟨true,.bare x⟩ ⟨g,none⟩ | none
        pure ⟨.undef,t,none,1⟩ : Option Observation).map pair := by
  rw [caught,sequence,perform_eq]
  cases LexicalDynamic.perform false caller ⟨true,.bare x⟩ ⟨g,none⟩ with
  | none => rfl
  | some out => rcases out with ⟨r,t⟩; cases r <;> rfl

end JsProof.Test262.LexicalDynamicComposition
