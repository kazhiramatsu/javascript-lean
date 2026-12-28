import Test262EvalResultTransfer
import Test262AnnexEvalPublication
import Test262FunctionAccessSteps

/-!
Enter lexical block and switch function bindings without the Annex B publication step in strict code. ReferenceError is an ordinary fresh object whose inherited constructor can be read through the prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

/-- The established ordinary-function realm, extended by the ReferenceError
constructor and prototype. Only the constructor link on its prototype is read. -/
def ctor := 11
def proto := 12
def referencePrototype : Object :=
  {properties := [hidden "constructor" (.object ctor) true]}

def realm : World :=
  let start : World := {helpers := .plain}
  let (_,h) := start.fresh .ctor (fn 1 "ReferenceError" 1 [link proto false])
  (h.fresh .plain referencePrototype).2

def start : State := {functions := realm}

theorem intrinsic :
    realm.heap.node ctor = some (fn 1 "ReferenceError" 1 [link proto false]) ∧
    realm.heap.node proto = some referencePrototype ∧
    realm.role ctor = .ctor :=
  ⟨rfl,rfl,rfl⟩

def errorObject : Object := {prototype := some proto}

def reference (s : State) : V × State :=
  let (id,h) := s.functions.fresh .plain errorObject
  (.object id,{s with functions := h})

def inherited (v : V) (s : State) : Option V := do
  let .object i := v | none
  let (.normal value,_) ← Objects.get poisonCall s.functions.heap i (key "constructor") v 2 | none
  pure value

theorem fresh (s : State) :
    (reference s).2.globals = s.globals ∧
    ∃ i, (reference s).1 = .object i ∧ s.functions.heap.node i = none ∧
      (reference s).2.functions.heap.node i = some errorObject ∧
      ∀ k v, s.functions.heap.node k = some v → (reference s).2.functions.heap.node k = some v :=
  ⟨rfl,_,rfl,Objects.Heap.allocate_fresh _ errorObject,Objects.Heap.node_allocate _ errorObject,
    fun _ _ had => Objects.Heap.allocate_preserves had errorObject⟩

theorem inherited_reference {s : State}
    (prototype : s.functions.heap.node proto = some referencePrototype) :
    inherited (reference s).1 (reference s).2 = some (.object ctor) := by
  obtain ⟨i,id,_,here,keep⟩ := (fresh s).2
  have read : Objects.Get poisonCall (reference s).2.functions.heap i (key "constructor") (.object i) 2
      (.normal (.object ctor),(reference s).2.functions.heap) :=
    ⟨_,.parent here rfl rfl (.own (keep _ _ prototype) rfl),.data⟩
  rw [id]
  exact repack (Objects.get_iff.mp read) rfl

inductive Place where
  | block | selected | fallback
  deriving Lean.ToExpr,DecidableEq

def Place.form : Place → AnnexEval.Form
  | .block => .block
  | .selected => .selectedCase
  | .fallback => .fallback

def Place.raw (directive : Bool) : Place → EvalResult.Completion
  | .block => if directive then .normal (str "use strict") else .empty
  | _ => .normal .undef

def privateFrame (s : State) := AnnexEval.enter s .undef

def strictBlock (s : State) (directive : Bool) (form : Place) :
    Option (EvalResult.Completion × State) := do
  let some .f := form.form.selected | none
  pure (Place.raw directive form,(privateFrame s).state)

theorem selected (s : State) (directive : Bool) (form : Place) :
    strictBlock s directive form = some (Place.raw directive form,(privateFrame s).state) ∧
    AnnexEval.invoke (privateFrame s).state (privateFrame s).localF = some .undef ∧
    (privateFrame s).state.globals = s.globals ∧ (privateFrame s).state.locals = s.locals := by
  refine ⟨?_,AnnexEval.newly_callable s .undef,rfl,rfl⟩
  rw [strictBlock,AnnexEval.selects]
  rfl

theorem no_publication (form : Place) (directive : Bool) :
    (privateFrame start).state.functions.heap.node proto = some referencePrototype ∧
    (privateFrame start).state.globals.own (key "f") = none ∧
    strictBlock start directive form = some (Place.raw directive form,(privateFrame start).state) :=
  ⟨rfl,rfl,(selected start directive form).1⟩

def throwMissing (s : State) : EvalResult.Completion × State :=
  (.thrown (reference s).1,(reference s).2)

def readF (s : State) : Option (EvalResult.Completion × State) :=
  match s.globals.own (key "f") with
  | none => some (throwMissing s)
  | some (.data v _ _ _) => some (.normal v,s)
  | _ => none

def unresolvable (s : State) (strict : Bool) : Option (EvalResult.Completion × State) := do
  let none := s.globals.own (key "unresolvable") | none
  if strict then pure (throwMissing s)
  else
    let g ← LexicalDynamic.put s.globals (key "unresolvable") (.primitive .null)
    pure (.normal (.primitive .null),{s with globals := g})

theorem missing_write {s : State} (missing : s.globals.own (key "unresolvable") = none)
    (openGlobal : s.globals.extensible = true) :
    unresolvable s true = some (throwMissing s) ∧
    (throwMissing s).2.globals = s.globals ∧
    ∃ t, unresolvable s false = some (.normal (.primitive .null),t) ∧
      t.globals.own (key "unresolvable") = some (.fresh (.primitive .null)) := by
  obtain ⟨g,ok,value,_⟩ := LexicalDynamic.assign_new missing openGlobal (.primitive .null)
  rw [unresolvable,unresolvable,missing]
  exact ⟨rfl,rfl,_,repack ok rfl,value⟩

end JsProof.Test262.EvalStrictness
