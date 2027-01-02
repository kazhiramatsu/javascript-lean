import FlowFunctionAccessThrow
import FlowLinearIsolate
import Test262StrictCaller

/-!
The receiver and callable occupy a private heap. Only the dispatch
log and the heap of the invoked function cross that boundary. The
dispatcher really runs the child program, so a successful child does
not become a TypeError by assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StrictCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap ObjectId)
open Values (Text)
open GeneratorMeta (V key)
open FunctionAccess (Store Layout Log invoke realm readEvent receiver)
open StrictCaller (Operation Field Compiled Propagates)
variable {h t : Store} {k : Key} {literal : Bool} {op : Operation} {dynamic : Bool}
  {frames : List StrictCaller.Frame} {name : String} {p : StrictCaller.Program}

abbrev Reply := Objects.Completion V
abbrev Action := Code Store Reply
abbrev Local := Heap (Store × Log)

def pack (object : Object) (log : Log) (h : Store) : Local :=
  ⟨[object,{}],(h,log)⟩

def install (k : Key) (literal : Bool) (op : Operation) : Code Local Unit :=
  .read fun world =>
    fetch (Objects.Properties.define {} k (Operation.fields literal op)) fun o =>
      .write (pack o world.extra.2 world.extra.1) (.done ())

def home (k : Key) (literal : Bool) (op : Operation) (h : Store) :=
  pack (StrictCaller.installed k literal op) [] h

theorem install_eq (k literal op h) :
    store (install k literal op) (pack {} [] h) = some (home k literal op h) := by
  rw [install,store_read,Objects.Properties.define_iff.mpr (StrictCaller.install_ok ..)]
  rfl

theorem hit (k literal op h) :
    Objects.search (home k literal op h) 0 k 1 =
      some (some ⟨0,Operation.descriptor literal op⟩) := by
  rw [Objects.search]
  change (match some (StrictCaller.installed k literal op) with
    | none => none
    | some o => match o.own k with
      | some d => some (some (⟨0,d⟩ : Objects.Found))
      | none => match o.prototype with
        | none => some none
        | some parent => Objects.search (home k literal op h) parent k 0) = _
  dsimp only [StrictCaller.installed]
  rw [Object.own_put]

def dispatch (child : Action) : Flow.OrdinaryAccess.Dispatcher (Store × Log) Empty Empty :=
  fun fn self args => .read fun world =>
    let history := world.extra.2 ++ [(fn,self,args)]
    .write {world with extra := (world.extra.1,history)} <|
    (isolate world.extra.1 child).bind fun out =>
      .write {world with extra := (out.2,history)} (.done out.1)

theorem dispatch_eq (child : Action) (fn self args) (world : Local) :
    effect (dispatch child fn self args) world =
      (effect child world.extra.1).map fun r =>
        (r.1,{world with extra := (r.2,world.extra.2 ++ [(fn,self,args)])}) := by
  rw [dispatch,effect,effect,sequence,isolate_eq]
  cases effect child world.extra.1 <;> rfl

def hook (k : Key) (child : Action) : Operation → Code Local Reply
  | .read => Flow.OrdinaryAccess.get (dispatch child) 0 k (.object 0) 1
  | .write n =>
    Flow.OrdinaryAccess.strict (dispatch child) 0 k (Operation.value n) (.object 0) 1

def returned : Operation → Reply → Reply
  | .write n,.normal _ => .normal (Operation.value n)
  | _,other => other

def finished (k : Key) (literal : Bool) (op : Operation) (h : Store) :=
  pack (StrictCaller.installed k literal op) [(1,.object 0,op.arguments)] h

theorem hook_eq (child k literal op h) :
    effect (hook k child op) (home k literal op h) =
      (effect child h).map fun r => (returned op r.1,finished k literal op r.2) := by
  cases op with
  | read =>
    rw [hook,Flow.OrdinaryAccess.get,sequence,
      implementation_eq (Flow.OrdinaryAccess.lookup_iff ..),hit]
    dsimp only [Option.map,Bind.bind,Option.bind,Operation.descriptor,Flow.OrdinaryAccess.read]
    rw [dispatch_eq]
    dsimp only [home,pack]
    cases effect child h with
    | none => rfl
    | some pair => obtain ⟨c,t⟩ := pair; cases c <;> rfl
  | write n =>
    rw [hook,Flow.OrdinaryAccess.strict,Flow.ObjectEffect.next,sequence,
      Flow.OrdinaryAccess.set,sequence,implementation_eq (Flow.OrdinaryAccess.lookup_iff ..),hit]
    dsimp only [Option.map,Bind.bind,Option.bind,Operation.descriptor,Flow.OrdinaryAccess.write]
    rw [Flow.ObjectEffect.next,sequence,dispatch_eq]
    dsimp only [home,pack]
    cases effect child h with
    | none => rfl
    | some pair => obtain ⟨c,t⟩ := pair; cases c <;> rfl

end JsProof.Test262.StrictCallerComposition
