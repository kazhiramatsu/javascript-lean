import Test262ChainCall

/-!
Own name projection for five object-producing expressions. These expressions create no escaping closures and expose only name. The function declaration called via Function.prototype.call is separate. That argument object is allocated after the inherited method read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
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
open ChainCall (Memory Store)

namespace Names

inductive Kind where
  | ordinary | cls | generator | asyncFn | asyncGenerator
  deriving Lean.ToExpr

def Kind.name : Kind → String
  | .cls => "Foo"
  | _ => "a"

def constructor (h : Store) (name : String) (writable : Bool) :=
  let (p,t) := h.allocate (FunctionNew.ordinaryPrototype (h.nodes.length+1))
  t.allocate (GeneratorMeta.fn Brand.function.prototype name 0 [GeneratorMeta.link p writable])

def parent (h : Store) (kind : Kind) :=
  let label := match kind with
    | .generator => "GeneratorFunction"
    | .asyncGenerator => "AsyncGeneratorFunction"
    | _ => "AsyncFunction"
  h.allocate {prototype := some Brand.function.prototype,properties := [GeneratorMeta.tagged label]}

def generator (h : Store) (k : Kind) :=
  let (base,t) := parent h k
  let (intrinsic,u) := t.allocate {prototype := some Brand.ordinary.prototype}
  let (p,w) := u.allocate {prototype := some intrinsic}
  w.allocate (GeneratorMeta.fn base k.name 0 [GeneratorMeta.link p true])

def make (h : Store) : Kind → ObjectId × Store
  | .ordinary => constructor h "a" true
  | .cls => constructor h "Foo" false
  | .asyncFn =>
    let (p,t) := parent h .asyncFn
    t.allocate (GeneratorMeta.fn p "a" 0)
  | k => generator h k

def HasName (name : String) (h : Store) (i : ObjectId) :=
  ∃ o, h.node i = some o ∧
    o.own (key "name") = some (.data (str name) false false true)

theorem assigned (h : Store) (base : ObjectId) (s : String) (ps : List (Key × Descriptor)) :
    let (i,t) := h.allocate (GeneratorMeta.fn base s 0 ps)
    HasName s t i := ⟨_,h.node_allocate _,rfl⟩

theorem metadata (h : Store) (k : Kind) :
    let (i,t) := make h k
    HasName k.name t i ∧ t.extra = h.extra := by
  cases k <;> exact ⟨assigned ..,rfl⟩

theorem access (h : Store) (k : Kind) (call : Objects.Calls Memory) :
    let (i,t) := make h k
    Objects.Get call t i (key "name") (.object i) 1 (.normal (str k.name),t) := by
  obtain ⟨o,atSlot,own⟩ := (metadata h k).1
  exact ⟨_,.own atSlot own,.data⟩

end Names

namespace Receiver

def callId := ChainCall.initial.nodes.length

def realm : Store :=
  let (_,h) := ChainCall.initial.allocate (GeneratorMeta.fn Brand.function.prototype "call" 1)
  let template := ObjectBox.prototype .function
  h.setNode Brand.function.prototype
    (template.put (key "call") (.data (.object callId) true false true))

def setup (a fn2 : Nat) :=
  let (f,t) := Names.constructor realm "fn" true
  let t := ChainCall.bind t "fn" (.object f)
  let t := ChainCall.plain t "f2" (.result (.record fn2))
  let t := ChainCall.plain t "f3" (.result (.value .undef))
  let (i,u) := ChainCall.object t "b" (num a)
  ChainCall.bind u "a" (.object i)

def apply (h : Store) (f receiver : V) (args : List V) : Option (Outcome Memory V) := do
  guard (f = .object callId ∧ ChainCall.lookup h "fn" = some receiver)
  let [self] := args | none
  run ChainCall.ops h (.value self) [ChainCall.Read.dot "a"]

def ops : Ops Memory V Nat where
  read := ChainFlow.data
  index h v := some (.normal v,h)
  arguments h n :=
    let (i,t) := ChainCall.object h "a" (num n)
    some (.normal [.object i],t)
  invoke := apply

def invoke (h : Store) (n : Nat) := do
  let f ← ChainCall.lookup h "fn"
  run ops h (.property f (str "call") f) [.next false (.apply n)]

theorem receiver {h f t}
    (found : ChainCall.lookup h "fn" = some f)
    (hit : ChainFlow.data h f (str "call") f = some (.normal (.object callId),t))
    (same : ChainCall.lookup t "fn" = some f) (n : Nat) :
    let (i,u) := ChainCall.object t "a" (num n)
    invoke h n = run ChainCall.ops u (.value (.object i)) [ChainCall.Read.dot "a"] := by
  rw [invoke,found]
  dsimp only [Bind.bind,Option.bind]
  rw [ChainFlow.call_receiver (ops := ops) (a := n)
    (u := (ChainCall.object t "a" (num n)).2)
    (args := [.object (ChainCall.object t "a" (num n)).1]) hit rfl rfl]
  dsimp only [ops]
  rw [apply,permit ⟨rfl,same⟩]
  rfl

end Receiver

end JsProof.Test262.ChainMember
