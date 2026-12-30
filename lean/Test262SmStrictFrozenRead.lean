import Test262SmStrictWritesOperation
import ObjectIntegrityOrdinary
import ObjectCompoundEnv

/-!
The outer function's hits++ inherits its Script mode. The nested direct eval forms are parsed separately. Each fresh, initially configurable target must undergo the ordinary frozen integrity-level operation before evaluating delete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFrozen
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open SmStrictWrites (Store calls arithmetic)
open Objects.Compound
open JsProof.Test262.Compound.ArithmeticNumber (sum)

structure Program where
  start : Nat
  name : Text
  pair : Row
  expected : Nat
  deriving Repr,Lean.ToExpr

abbrev lex := SmGeneratorSyntax.lex

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← numberToken (← take [.word "var",.word "hits",.eq] ts)
  let t ← take [.semi,.word "var",.word "p",.eq,.lc,.word "toString",.colon,
    .word "function",.lp,.rp,.lc,.word "hits"] t
  let t ← tight (← take [.increment,.semi,.word "return"] (← tight t))
  let (name,t) ← textToken t
  let t ← finish (← take [.rc,.rc] (← finish t))
  let (a,t) ← SmStrictBehavior.row t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "hits",.comma] t
  let (count,t) ← numberToken t
  let [] ← finish (← take [.rp] t) | none
  pure ⟨n,name,a,count⟩

structure Query where
  strict : Bool
  value : Text

def shape : SmStrictSyntax.Shape Query := fun strict ts => do
  let t ← take [.word "var",.word "o",.eq,.word "Object",.dot,.word "freeze",.lp,.lc,
    .word "noconfig",.colon] ts
  let (v,t) ← textToken t
  let t ← take [.rc,.rp,.semi,.word "delete",.word "o",.lb,.word "p",.rb] t
  let [] ← finish t | none
  pure ⟨strict,v⟩

def g := 1
def pId := 2
def f := 3
def sym := 7
def field := key "noconfig"

def initial (p : Program) : Store :=
  ⟨[{}, {prototype:=some 0,properties:=[
      (key "hits",.data (num p.start) true true false),(key "p",.data (.object pId) true true false)]},
    {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object f))]},
    {prototype:=some 0}],()⟩

def literal (q : Query) : Object :=
  {prototype:=some 0,properties:=[(field,.fresh (.primitive (.text q.value)))]}

def frozen (q : Query) := Integrity.protect .frozen (literal q)

def enter (h : Store) (q : Query) : Store :=
  (h.allocate (literal q)).2.setNode h.nodes.length (frozen q)

theorem created (h : Store) (q : Query) :
    h.node h.nodes.length = none ∧
    Integrity.Runs Integrity.ordinary (h.allocate (literal q)).2 h.nodes.length
      (.set .frozen) (.normal true,enter h q) ∧
    (enter h q).node h.nodes.length = some (frozen q) ∧
    (frozen q).own field = some (.data (.primitive (.text q.value)) false true false) ∧
    Integrity.Holds .frozen (frozen q) := by
  have distinct : (literal q).Unique := by
    change [field].Nodup
    exact .cons (fun _ m => nomatch m) .nil
  exact ⟨h.allocate_fresh (literal q),
    Integrity.run_iff.mp (Integrity.run_set (h.node_allocate _) distinct .frozen),
    Heap.node_setNode (h.node_allocate _) _,rfl,Integrity.protect_holds _ _⟩

end JsProof.Test262.SmStrictFrozen
