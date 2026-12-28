import Test262ChainCallTemplate

/-!
A typed registry distinguishes ordinary declaration bodies, methods and newly returned arrows. Calls record the reference receiver and evaluated arguments. All bodies in this fragment ignore this. No implicit this substitution changes their result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainCall
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)

inductive Product where
  | record (x : Nat)
  | nested (x : Nat)
  | singleton (x : Nat)
  | empty
  | value (x : Datum)
  deriving Lean.ToExpr

inductive Body where
  | result (out : Product)
  | arrow (out : Product)
  deriving Lean.ToExpr

inductive Argument where
  | empty
  | tag (text : Text)
  deriving Lean.ToExpr

structure Event where
  callee : ObjectId
  receiver : V
  args : List V

structure Memory where
  locals : List (String × V) := []
  bodies : List (ObjectId × Body) := []
  calls : List Event := []

abbrev Store := Heap Memory

def initial : Store := ⟨ObjectBox.initial.nodes,{}⟩

def bind (h : Store) (x : String) (v : V) : Store :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

def lookup (h : Store) (x : String) := ValueChoice.getLocal x h.extra.locals

theorem bound (h : Store) (x : String) (v : V) : lookup (bind h x v) x = some v := by
  change ValueChoice.getLocal x ((x,v)::_) = _
  rw [ValueChoice.getLocal,ite_eq_left rfl]

def object (h : Store) (x : String) (v : V) :=
  h.allocate {prototype := some Brand.ordinary.prototype,properties := [(key x,.fresh v)]}

def array (h : Store) (xs : List V) :=
  h.allocate (Objects.Arrays.build (some Brand.array.prototype) xs.length (xs.map some))

def result (h : Store) : Product → V × Store
  | .record x =>
    let (i,t) := object h "a" (num x)
    (.object i,t)
  | .nested x =>
    let (i,t) := object h "b" (num x)
    let (j,u) := object t "a" (.object i)
    (.object j,u)
  | .singleton x =>
    let (i,t) := object h "a" (num x)
    let (j,u) := array t [.object i]
    (.object j,u)
  | .empty =>
    let (i,t) := array h []
    (.object i,t)
  | .value d => (.primitive d,h)

def register (h : Store) (i : ObjectId) (body : Body) : Store :=
  {h with extra := {h.extra with bodies := (i,body)::h.extra.bodies}}

def code (i : ObjectId) : List (ObjectId × Body) → Option Body
  | [] => none
  | (j,b)::xs => if i = j then some b else code i xs

theorem registered (h : Store) (i : ObjectId) (body : Body) :
    code i (register h i body).extra.bodies = some body := by
  change code i ((i,body)::_) = _
  rw [code,ite_eq_left rfl]

def plain (h : Store) (name : String) (b : Body) : Store :=
  let (p,h) := h.allocate (FunctionNew.ordinaryPrototype (h.nodes.length+1))
  let (f,h) := h.allocate (GeneratorMeta.fn Brand.function.prototype name 0
    [GeneratorMeta.link p true])
  bind (register h f b) name (.object f)

def method (h : Store) (x : Nat) : Store :=
  let (f,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype "fn" 0)
  let (p,u) := object (register t f (.result (.value (.number (.ofNat x))))) "fn" (.object f)
  bind u "obj" (.object p)

def eval (h : Store) : Body → V × Store
  | .result out => result h out
  | .arrow out =>
    let (f,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype "" 0)
    (.object f,register t f (.result out))

def enter (h : Store) (i : ObjectId) (r : V) (args : List V) : Store :=
  {h with extra := {h.extra with calls := h.extra.calls ++ [⟨i,r,args⟩]}}

def invoke (h : Store) (f r : V) (args : List V) : Option (Outcome Memory V) := do
  let .object i := f | none
  let b ← code i h.extra.bodies
  let (v,t) := eval (enter h i r args) b
  pure (.normal v,t)

def inputs (h : Store) : Argument → Option (Outcome Memory (List V))
  | .empty => some (.normal [],h)
  | .tag s =>
    let (i,t) := Template.get h s none
    some (.normal [.object i],t)

def ops : Ops Memory V Argument where
  read := ChainFlow.data
  index h k := some (.normal k,h)
  arguments := inputs
  invoke := invoke

theorem recorded {h i receiver args v t}
    (ran : invoke h (.object i) receiver args = some (.normal v,t)) :
    ∃ body, code i h.extra.bodies = some body ∧
      eval (enter h i receiver args) body = (v,t) ∧
      t.extra.calls = h.extra.calls ++ [⟨i,receiver,args⟩] := by
  obtain ⟨b,found,eq⟩ := unpack ran
  cases eq
  refine ⟨b,found,rfl,?_⟩
  cases b with
  | result out => cases out <;> rfl
  | arrow => rfl

theorem fresh_arrow (h : Store) (out : Product) :
    let (i,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype "" 0)
    let u := register t i (.result out)
    eval h (.arrow out) = (.object i,u) ∧ h.node i = none ∧
      code i u.extra.bodies = some (.result out) ∧
      (∀ j o, h.node j = some o → u.node j = some o) :=
  ⟨rfl,h.allocate_fresh (GeneratorMeta.fn Brand.function.prototype "" 0),registered ..,
    fun _ _ before => Heap.allocate_preserves before (GeneratorMeta.fn Brand.function.prototype "" 0)⟩

theorem tagged (h : Store) (s : Text) :
    ∃ i t, inputs h (.tag s) = some (.normal [.object i],t) ∧
      t.node i = some (Template.cooked s (i+1)) ∧ t.node (i+1) = some (Template.raw s) ∧
      t.extra = h.extra := by
  obtain ⟨_,_,first,second,_⟩ := Template.built h s
  exact ⟨_,_,rfl,first,second,rfl⟩

end JsProof.Test262.ChainCall
