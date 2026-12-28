import Test262ChainAwaitPause
import Test262FunctionNewRealm
import ObjectArrayDefine

/-!
Ordinary property reads and fresh string wrappers. A resumed array literal installs the second slot using the exotic define operation, preserving slot zero. Object-valued promise inputs require an explicit no-then read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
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
open AsyncEdge (Op World Driver Execution Transition)

structure Memory where
  identity : Option ObjectId := none
  calls : List (V × V) := []

abbrev Store := Heap Memory

def initial (hasFunction : Bool) : Store :=
  let (_,h) := (FunctionNew.base ({} : Memory)).allocate (Objects.Arrays.build (some 0) 0 [])
  let (_,h) := h.allocate {prototype := some 0}
  if hasFunction then
    let (e,t) := FunctionNew.ordinary h "e" 1
    {t with extra := {identity := some e}}
  else h

def array (h : Store) (ns : List Nat) :=
  h.allocate (Objects.Arrays.build (some 4) ns.length (ns.map fun n => some (num n)))

def object (h : Store) (k : String) (v : V) :=
  h.allocate {prototype := some 0,properties := [(key k,.fresh v)]}

def box := Objects.Assign.freshBox (fun _ => some 5) (fun s _ _ => s : Memory → ObjectId → V → Memory)

def read (h : Store) (base raw receiver : V) : Option (Outcome Memory V) :=
  match base with
  | .primitive (.text _) => do
    let (.normal i,t) ← box h base | none
    ChainFlow.data t (.object i) raw receiver
  | _ => ChainFlow.data h base raw receiver

theorem read_unit {h raw receiver out} {s : Text}
    (ok : read h (.primitive (.text s)) raw receiver = some out) :
    ∃ (i : ObjectId) (o : Object) (t : Store) (k : Key) (v : V), h.node i = none ∧ t.node i = some o ∧
      Objects.Assign.wrapper (fun _ => some 5) (.primitive (.text s)) = some o ∧
      ChainFlow.keyOf raw = some k ∧ out = (.normal v,t) ∧
      ∀ calls, Objects.Get calls t i k receiver t.nodes.length (.normal v,t) := by
  obtain ⟨⟨c,t⟩,boxed,got⟩ := unpack ok
  obtain ⟨i,o,shape,eq,absent,made,_⟩ := Objects.Assign.freshBox_effect boxed
  cases eq
  obtain ⟨_,_,converted,eq,access⟩ := ChainFlow.data_get got
  exact ⟨i,o,t,_,_,absent,made,shape,converted,eq,access⟩

def invoke (h : Store) (f receiver : V) (args : List V) : Option (Outcome Memory V) := do
  let .object i := f | none
  let [v] := args | none
  guard (h.extra.identity = some i)
  pure (.normal v,{h with extra := {h.extra with calls := (receiver,v)::h.extra.calls}})

def ops : Ops Memory V V where
  read := read
  index h k := some (.normal k,h)
  arguments h v := some (.normal [v],h)
  invoke := invoke

def second (h : Store) (i : ObjectId) (v : V) : Option Store := do
  let o ← h.node i
  guard (Objects.Arrays.lengthOf o = some (1,true))
  guard (o.own (Objects.Assign.indexKey 1) = none ∧ o.extensible = true)
  let t ← Objects.Arrays.defineSlot o 1 true (Objects.Assign.indexKey 1) (.fresh v)
  pure (h.setNode i t)

theorem installed {h i v t} (ok : second h i v = some t) :
    ∃ (o after : Object), h.node i = some o ∧ t.node i = some after ∧
      after.own (Objects.Assign.indexKey 1) = some (.fresh v) ∧
      after.own (Objects.Assign.indexKey 0) = o.own (Objects.Assign.indexKey 0) ∧
      Objects.Arrays.lengthOf after = some (2,true) ∧
      ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,len,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨after,made,done⟩ := unpack ok
  cases done
  refine ⟨o,after,node,Heap.node_setNode node _,Objects.Arrays.defined_slot made,
    Objects.Arrays.defined_frame made (by decide) (by decide),?_,
    fun j ne => Heap.node_setNode_other _ ne _⟩
  exact Objects.Arrays.defined_length made
    (Objects.Arrays.indexKey_parses (i := 1) (by decide)) (allowed len)

def encode (h : Store) : V → Option Async.Value
  | .primitive d => some (.scalar d)
  | .object i => do
    let (.normal .undef,_) ← read h (.object i) (str "then") (.object i) | none
    pure (.object i)
  | .symbol _ => none

def decode : Async.Value → Option V
  | .scalar d => some (.primitive d)
  | .object i => some (.object i)
  | _ => none

theorem no_adoption {h i v} (ok : encode h (.object i) = some v) :
    v = .object i ∧ ∀ call, Objects.Get call h i (key "then") (.object i)
      h.nodes.length (.normal .undef,h) := by
  obtain ⟨⟨_,_⟩,read,done⟩ := unpack ok
  obtain ⟨_,v',name,eq,get⟩ := ChainFlow.data_get read
  cases name; cases eq
  cases v' with
  | primitive d =>
    cases d <;> cases done
    exact ⟨rfl,get⟩
  | _ => cases done

end JsProof.Test262.ChainAwait
