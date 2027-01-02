import FlowEvalScopesReceiver
import Test262EvalScopesHeritage

/-!
Create the outer x and inner x in separate records, run both queries
and restore the outer chain. The chosen record depends on directness,
not the contents of the inner string's directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}
open EvalScopes (Source LabelTest labelled literal assertion testcase)
variable {p : LabelTest}


open EvalScopes (Heritage Call variableSlot)
variable {test : Heritage}

def emptyHeritage := EvalScopes.initial
  [variableSlot "actualStrict" .undef,variableSlot "actualNonStrict" .undef] []

def prepare (p : Heritage) : Code State Unit :=
  (modify fun s : State => {s with chain := .frame 0 :: s.chain,outer := .frame 0 :: s.outer}).bind
    fun _ => (bindCell 0 "x" (literal p.outside)).bind fun _ =>
      (modify fun s : State => s.frame 4).bind fun _ => bindCell 4 "x" (literal p.inside)

theorem prepare_eq (p : Heritage) :
    store (prepare p) emptyHeritage = some p.environment := rfl

theorem owner (p : Heritage) (direct strict : Bool) :
    let s := p.environment.enter 6 direct
    Trace (EvalReference.read (context "x" strict) s.chain) s.heap
      (Heritage.owner direct,p.answer direct) s.heap :=
  EvalReference.read_iff.mpr (EvalScopes.chosen p strict direct)

def output (caller directive : Bool) (c : Call) (name : String) : Code State Unit :=
  insist (EvalScopes.identified c directive) <|
    (invoke caller c.route c.text).bind fun v => update name v

theorem output_eq (caller directive : Bool) (s : State) (c : Call) (name : String) :
    store (output caller directive c name) s = EvalScopes.output caller directive s c name := by
  rw [output,store_test,EvalScopes.output]
  apply continue_eq
  intro _
  exact store_on (invoke_eq ..) (fun _ _ => update_eq ..)

theorem output_iff {directive c} :
    Trace (output caller directive c name) s () t ↔ EvalScopes.Wrote caller directive s c name t := by
  rw [Trace,store_trace,output_eq,EvalScopes.output_iff]

def heritage (caller : Bool) (p : Heritage) : Code State Unit :=
  (prepare p).bind fun _ =>
    (output caller false p.nonStrict "actualNonStrict").bind fun _ =>
      (output caller true p.strict "actualStrict").bind fun _ =>
        (modify EvalScopes.restoreGlobal).bind fun _ => .read fun t =>
          require (t.slot "actualNonStrict" = some (.data (literal p.first) true true false)) <|
            require (t.slot "actualStrict" = some (.data (literal p.last) true true false)) <|
              require (EvalScopes.findCell 0 "x" t.heap.extra = some (literal p.outside)) (.done ())

theorem heritage_eq (caller : Bool) (p : Heritage) :
    store (heritage caller p) emptyHeritage = EvalScopes.heritage caller p := by
  rw [heritage,store_prefix (prepare_eq ..),EvalScopes.heritage]
  apply store_after (output_eq ..)
  intro s
  apply store_after (output_eq ..)
  intro u
  rw [store_prefix (modify_eq ..),store_read,store_require]
  apply continue_eq
  intro _
  rw [store_require]
  apply continue_eq
  intro _
  rw [store_require];rfl

theorem heritage_iff :
    Trace (heritage caller test) emptyHeritage () t ↔ EvalScopes.Inherited caller test t := by
  rw [Trace,store_trace,heritage_eq,EvalScopes.heritage_iff]

end JsProof.Test262.EvalScopesComposition
