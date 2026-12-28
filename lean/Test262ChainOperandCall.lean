import Test262ChainOperandSpread
import Test262CompoundNumbers

/-!
Optional application, including the missing third parameter, the Number-to-String built-in and left-associated additions on already rounded binary64 values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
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
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

namespace Call
open Spread (Log)

def start : Heap Log :=
  let (_,h) := (FunctionNew.base ([] : Log)).allocate (Objects.Arrays.build (some 0) 0 [])
  let (_,h) := h.allocate (GeneratorMeta.fn 1 "String" 1)
  (FunctionNew.ordinary h "fn" 2).2

def user := 7
def builtin := 5

theorem length (calls : Objects.Calls Log) :
    Objects.Get calls start user (key "length") (.object user) start.nodes.length
      (.normal (num 2),start) := by
  exact ⟨_,.own (o := FunctionNew.ordinaryFunction "fn" 2 6) rfl rfl,.data⟩

def sum (x y z : Number) : Option V := do
  let first ← Compound.ArithmeticNumber.sum x y
  let value ← Compound.ArithmeticNumber.sum first z
  pure (.primitive (.number value))

def body (fallback : Number) : List V → Option V
  | [.primitive (.number x),.primitive (.number y)] |
    [.primitive (.number x),.primitive (.number y),.primitive .undef] => sum x y fallback
  | [.primitive (.number x),.primitive (.number y),.primitive (.number z)] => sum x y z
  | _ => none

theorem missing (x y d : Number) :
    body d [.primitive (.number x),.primitive (.number y)] =
      body d [.primitive (.number x),.primitive (.number y),.undef] := rfl

theorem supplied (x y z d : Number) :
    body d [.primitive (.number x),.primitive (.number y),.primitive (.number z)] =
      sum x y z := rfl

def stringify : List V → Option V
  | [.primitive (.number n)] => do
    pure (.primitive (.text (← NumberText.render n)))
  | _ => none

theorem converted {n x}
    (ok : stringify [.primitive (.number n)] = some x) :
    ∃ s, x = .primitive (.text s) ∧ NumberText.spelling n = s ∧
      NumericText.toNumber s = some (NumberText.canonical n) := by
  obtain ⟨s,got,eq⟩ := unpack ok
  cases eq
  exact ⟨s,rfl,NumberText.render_iff.mp got⟩

inductive Arguments where
  | regular (ns : List Nat)
  | spread (ns : List Nat)
  deriving Lean.ToExpr

def args (h : Heap Log) : Arguments → Option (Outcome Log (List V))
  | .regular ns => some (.normal (ns.map num),h)
  | .spread ns => Spread.arguments h (ns.map num)

def result (fallback : Nat) (f : V) (xs : List V) : Option V :=
  if f = .object user then body (.ofNat fallback) xs
  else if f = .object builtin then stringify xs
  else none

def ops (fallback : Nat) : Ops Log V Arguments where
  read := ChainFlow.data
  index h raw := some (.normal raw,h)
  arguments := args
  invoke h f _ xs := do pure (.normal (← result fallback f xs),h)

def evaluate (d : Nat) (h : Heap Log) (f : V) (a : Arguments) :=
  run (ops d) h (.value f) [.next true (.apply a)]

theorem skipped (d : Nat) (h : Heap Log) (ns : List Nat) :
    evaluate d h .undef (.spread ns) = some (.normal .undef,h) := rfl

theorem called {d : Nat} {h t : Heap Log} {a : Arguments} {vs : List V} {id : ObjectId}
    (actual : args h a = some (.normal vs,t)) :
    evaluate d h (.object id) a =
      (result d (.object id) vs).map (fun v => (.normal v,t)) := by
  change chain (chain (args h a) _) _ = _
  rw [actual]
  dsimp only [chain,ops,Outcome.bind,Bind.bind,Option.bind]
  cases result d (.object id) vs <;> rfl

theorem applied {d : Nat} {h t : Heap Log} {ns : List Nat} {v : V}
    (actual : Spread.Delivered h (ns.map num) t) (got : body (.ofNat d) (ns.map num) = some v) :
    Runs (ops d) h (.value (.object user)) [.next true (.apply (.spread ns))] (.normal v,t) ∧
    t.extra = h.extra ++ ns.map num := by
  have delivered : args h (.spread ns) = some (.normal (ns.map num),t) :=
    Spread.arguments_iff.mpr actual
  constructor
  · apply run_iff.mp
    change evaluate d h (.object user) _ = _
    rw [called delivered,result,ite_eq_left rfl,got]
    rfl
  · obtain ⟨_,_,_,_,_,_,saved⟩ := actual
    exact saved

end Call

end JsProof.Test262.ChainOperand
