import Test262HashbangFunctionBase
import Test262GeneratorMetaRealm
import ObjectRules

/-!
Projected ordinary intrinsic descriptors. Only the three function expressions use an inherited constructor lookup. The loop makes four attempts per kind. A caught SyntaxError is allocated relative to the reachable projection for that attempt. No thrown identity escapes to the next callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangFunction
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open GeneratorMeta (ascii key str fn hidden)
open JsProof.Objects
open JsProof.Objects.Assign (bind_some_iff)
open JsProof.Objects.DynamicFunction (Action Source Prepared prepare_iff)

def Kind.id : Kind → ObjectId
  | .ordinary => 2
  | .asyncFn => 3
  | .generator => 4
  | .asyncGenerator => 5

def Kind.base : Kind → ObjectId
  | .ordinary => 1
  | .asyncFn => 6
  | .generator => 7
  | .asyncGenerator => 8

def Kind.lookup : Kind → ObjectId
  | .ordinary => 12
  | .asyncFn => 9
  | .generator => 10
  | .asyncGenerator => 11

def Kind.field : Kind → Key
  | .ordinary => key "Function"
  | _ => key "constructor"

def constructor (k : Kind) : Object :=
  fn (if k matches .ordinary then 1 else 2) k.name 1 [hidden "prototype" (.object k.base) false false]

def base (k : Kind) : Object :=
  {prototype := some 1,properties := [hidden "constructor" (.object k.id)]}

def expression (k : Kind) := fn k.base "" 0

def store : Heap Unit :=
  ⟨[{},fn 0 "" 0 [hidden "constructor" (.object 2) true],
    constructor .ordinary,constructor .asyncFn,constructor .generator,constructor .asyncGenerator,
    base .asyncFn,base .generator,base .asyncGenerator,
    expression .asyncFn,expression .generator,expression .asyncGenerator,
    {properties := [hidden "Function" (.object 2) true]},
    {properties := [hidden "constructor" (.object 14) true]},
    fn 1 "SyntaxError" 1],()⟩

def calls : Calls Unit := fun _ _ _ h => (.typeError,h)

def Kind.Linked (k : Kind) : Prop :=
  Get calls store k.lookup k.field (.object k.lookup) 2 (.normal (.object k.id),store) ∧
  Get calls store k.id (key "name") (.object k.id) 1 (.normal (str k.name),store)

theorem linked (k : Kind) : k.Linked := by
  cases k <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

def syntaxObject : Object := {prototype := some 13}

theorem errorConstructor :
    let (i,h) := store.allocate syntaxObject
    store.node i = none ∧ h.node i = some syntaxObject ∧
    Get calls h i (key "constructor") (.object i) 2 (.normal (.object 14),h) :=
  ⟨store.allocate_fresh syntaxObject,store.node_allocate syntaxObject,get_iff.mpr rfl⟩

def Mode.newTarget (k : Kind) : Mode → Option ObjectId
  | .call => none
  | .construct => some k.id

def Mode.request (k : Kind) (m : Mode) := (m.newTarget k).getD k.id

theorem target (k : Kind) (m : Mode) : m.request k = k.id := by
  cases m <;> rfl

def label (m : Mode) (s : Slot) : String :=
  (match m with | .call => " Call" | .construct => " Construct") ++
  (match s with | .params => " argument" | .body => " body")

structure Arguments where
  callArg : Text
  callBody : Text
  constructArg : Text
  constructBody : Text
  deriving Repr, Lean.ToExpr

def Arguments.input (a : Arguments) : Mode → Slot → Text
  | .call,.params => a.callArg
  | .call,.body => a.callBody
  | .construct,.params => a.constructArg
  | .construct,.body => a.constructBody

def approved (a : Arguments) : Bool :=
  malformed a.callArg && malformed a.callBody &&
    malformed a.constructArg && malformed a.constructBody

def Checked (a : Arguments) (k : Kind) (m : Mode) (s : Slot) :=
  k.Linked ∧ m.request k = k.id ∧ Failed k s (a.input m s) ∧
  let (i,h) := store.allocate syntaxObject
  store.node i = none ∧ h.node i = some syntaxObject ∧
    Get calls h i (key "constructor") (.object i) 2 (.normal (.object 14),h)

theorem each (ok : approved a = true) (k : Kind) (m : Mode) (s : Slot) :
    Checked a k m s := by
  obtain ⟨abc,d⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ab
  refine ⟨linked k,target k m,failed k s ?_,errorConstructor⟩
  cases m <;> cases s
  · exact u
  · exact v
  · exact c
  · exact d

structure Attempt where
  kind : Kind
  mode : Mode
  slot : Slot
  args : List Text
  message : Text
  deriving Repr, Lean.ToExpr

def attempt (a : Arguments) (k : Kind) (m : Mode) (s : Slot) : Attempt :=
  ⟨k,m,s,s.args (a.input m s),ascii k.name ++ ascii (label m s)⟩

def round (a : Arguments) (k : Kind) : List Attempt :=
  [attempt a k .call .params,attempt a k .call .body,
   attempt a k .construct .params,attempt a k .construct .body]

def trace (a : Arguments) := kinds.flatMap (round a)

theorem length (a : Arguments) : (trace a).length = 16 := rfl

inductive CheckedAll (a : Arguments) : List Attempt → Prop
  | done : CheckedAll a []
  | next : Checked a k m s → CheckedAll a more → CheckedAll a (attempt a k m s :: more)

theorem block (ok : approved a = true) (k : Kind) (rest : CheckedAll a more) :
    CheckedAll a (round a k ++ more) :=
  .next (each ok k .call .params) (.next (each ok k .call .body)
    (.next (each ok k .construct .params) (.next (each ok k .construct .body) rest)))

theorem checkedAll (ok : approved a = true) : CheckedAll a (trace a) :=
  block ok .ordinary (block ok .asyncFn (block ok .generator (block ok .asyncGenerator .done)))

end JsProof.Test262.HashbangFunction
