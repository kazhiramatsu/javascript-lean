import FlowAnnexLocalCell
import Test262AnnexLocalRun

/-!
The lexical declaration is separate from the variable binding. Both
block invocations use the lexical cell. For a formal named arguments,
the local alias write is skipped and the outer value is read twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexEvalComposition (functions invoke invoke_eq)
open AnnexLocal (Params argumentsObject)

def enter (v : V) : Code State (Nat × Store × Store) :=
  (isolate [] (create 0 v)).bind fun before =>
    (named "arguments").bind fun i =>
      (isolate before.2 (create 1 (.object i))).bind fun inner =>
        .done (i,before.2,inner.2)

theorem enter_eq (v : V) (s : State) :
    effect (enter v) s =
      some (((AnnexLocal.named s "arguments").1,initialCell 0 v [],
        initialCell 1 (.object (AnnexLocal.named s "arguments").1) (initialCell 0 v [])),
        (AnnexLocal.named s "arguments").2) := by
  rw [enter,sequence,isolate_eq,store_effect,create_eq]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,named_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,isolate_eq,store_effect,create_eq]
  rfl

def implicitBody (v : V) : Code State (V × V × V) :=
  (enter v).bind fun (_,before,inner) =>
    (isolate inner (load 1)).bind fun lexical =>
      (invoke lexical.1).bind fun a =>
        (isolate before (replace 0 lexical.1)).bind fun after =>
          (isolate inner (load 1)).bind fun same =>
            (invoke same.1).bind fun b =>
              (isolate after.2 (load 0)).bind fun current => .done (a,b,current.1)

theorem implicit_eq (v : V) (s : State) :
    effect (implicitBody v) s = some ((.undef,.undef,.object (AnnexLocal.named s "arguments").1),
      (AnnexLocal.named s "arguments").2) := by
  let op := AnnexLocal.named s "arguments"
  let before := initialCell 0 v []
  let after := initialized 0 false (.object op.1) before
  let inner := initialCell 1 (.object op.1) before
  have call : effect (invoke (.object op.1)) op.2 = some (.undef,op.2) := by
    have ok : AnnexEval.invoke op.2 (.object op.1) = some .undef :=
      (AnnexLocal.callable s "arguments").1
    rw [invoke_eq,ok];rfl
  have peek : effect (isolate inner (load 1)) op.2 = some (((.object op.1 : V),inner),op.2) := rfl
  have write : effect (isolate before (replace 0 (.object op.1))) op.2 =
      some (((),after),op.2) := rfl
  rw [implicitBody,next (enter_eq ..)]
  dsimp only
  rw [next peek,next call,next write,next peek,next call]
  rfl

theorem implicit_iff :
    Trace (implicitBody v) s (q,r,Objects.Value.object i) t ↔
      AnnexLocal.enterArguments v s = some (q,r,.object i,t) := by
  rw [Trace,trace_iff,implicit_eq,(AnnexLocal.implicit_published v s).1]
  exact ⟨fun h => by cases h;rfl,fun h => by cases h;rfl⟩

def explicitBody (v : V) : Code State (V × V) :=
  (enter v).bind fun (_,before,_) =>
    (isolate before (load 0)).bind fun left =>
      (isolate left.2 (load 0)).bind fun right => .done (left.1,right.1)

theorem explicit_eq (v : V) (s : State) :
    effect (explicitBody v) s = some ((v,v),(AnnexLocal.named s "arguments").2) := by
  rw [explicitBody,next (enter_eq ..)]
  rfl

def arguments : Code State Nat :=
  functions.lift id (GeneratorMetaComposition.fresh .plain argumentsObject)

def tag : Code State V :=
  match argumentsObject.own Tagging.tagKey with
  | some _ => .blocked "arguments tag overridden"
  | none => fetch (GeneratorMeta.intrinsicHeap.node GeneratorMeta.objectProto) fun proto =>
    match proto.own Tagging.tagKey with
    | some _ => .blocked "inherited tag"
    | none => .done (Tagging.render (Tagging.builtin false {arguments := true}) .undef)

def calls (kind : Params) : Code State (List V) :=
  match kind.formals.find? (· == "arguments") with
  | some _ => .blocked "formal shadows arguments"
  | none => arguments.bind fun i =>
    tag.bind fun first => (implicitBody (.object i)).bind fun (a,b,v) =>
      .read fun t => .done [first,a,b,str (t.functions.typeof v)]

def transfer (s : State) := (AnnexLocal.named
  {s with functions := (s.functions.fresh .plain argumentsObject).2} "arguments").2

theorem calls_eq (kind : Params) (s : State) :
    effect (calls kind) s = some (AnnexLocal.implicitValues,transfer s) := by
  let before := s.functions.fresh .plain argumentsObject
  let arg := {s with functions := before.2}
  have yes : kind.formals.find? (· == "arguments") = none := by cases kind <;> rfl
  have ready : effect arguments s = some (before.1,arg) := by
    rw [arguments,lift_eq,GeneratorMetaComposition.fresh_eq];rfl
  have tagged : effect tag arg = some (str "[object Arguments]",arg) := rfl
  rw [calls,yes]
  dsimp only
  rw [next ready,next tagged,next (implicit_eq ..)]
  dsimp only [effect]
  have typ : (AnnexLocal.named arg "arguments").2.functions.typeof
      (.object (AnnexLocal.named arg "arguments").1) = "function" :=
    (AnnexLocal.callable arg "arguments").2
  rw [typ]
  rfl

theorem calls_iff {kind : Params} {values : List V} :
    Trace (calls kind) s values t ↔ AnnexLocal.calls kind s = some (values,t) := by
  rw [Trace,trace_iff,calls_eq,AnnexLocal.four]
  rfl

end JsProof.Test262.AnnexLocalComposition
