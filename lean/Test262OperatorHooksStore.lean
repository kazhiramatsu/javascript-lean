import Test262CompoundArithmetic
import Test262GeneratorMetaRealm
import Test262SymbolIdentity
import Test262AsyncFromSyncSyntax
import ObjectToDescriptor
import ObjectRules

/-!
Visible projection of one operand and its ordinary prototype chain. Each literal is fresh. The only cross-statement references are reassigned before any use. No handler can access an earlier receiver or this journal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

inductive Primitive where
  | numeric (n : Number)
  | raises (s : Text)
  deriving Repr, Lean.ToExpr

inductive Reply where
  | atom (p : Primitive)
  | fresh
  deriving Repr, Lean.ToExpr

/-- A valueOf that can return an object must have an explicit toString fallback. -/
inductive Literal where
  | direct (p : Primitive) (other : Option Reply)
  | both (second : Reply)
  | fallback (second : Reply)
  deriving Repr, Lean.ToExpr

inductive Visit where
  | inherited | value | string
  deriving Repr

abbrev Trace := List Visit
abbrev Store := Heap Trace
abbrev Result := Objects.Completion V
abbrev Answer := Outcome Trace V

def mark (h : Store) (m : Visit) : Store := {h with extra := h.extra ++ [m]}

def Primitive.answer : Primitive → Result
  | .numeric n => .normal (.primitive (.number n))
  | .raises s => .throwValue (.primitive (.text s))

def plain : Object := { prototype := some 0 }

def alloc (h : Store) := h.allocate plain

def Reply.answer (h : Store) : Reply → Answer
  | .atom p => (p.answer,h)
  | .fresh => (.normal (.object (alloc h).1),(alloc h).2)

def Reply.finish (h : Store) : Reply → Answer
  | .atom p => (p.answer,h)
  | .fresh => (.typeError,(alloc h).2)

def Literal.valueOf : Literal → Option Reply
  | .direct p _ => some (.atom p)
  | .both _ => some .fresh
  | .fallback _ => none

def Literal.toStringMethod : Literal → Option Reply
  | .direct _ other => other
  | .both r | .fallback r => some r

def Literal.object (o : Literal) : Object :=
  {prototype := some 0
   properties :=
    (if o.valueOf.isSome then [(Conversion.valueOfKey,.fresh (.object 3))] else []) ++
    (if o.toStringMethod.isSome then [(Conversion.toStringKey,.fresh (.object 4))] else [])}

def global (bound : Bool) : Object :=
  {prototype := some 0
   properties := if bound then [(key "object",.data (.object 2) true true false)] else []}

def heap (o : Literal) (bound : Bool) (events : Trace) : Store :=
  ⟨[{properties := [hidden "valueOf" (.object 8) true]},fn 0 "" 0,o.object,
    fn 1 "valueOf" 0,fn 1 "toString" 0,
    fn 1 "TypeError" 1 [hidden "prototype" (.object 6) false false],
    plain,{prototype := some 6},fn 1 "valueOf" 0,global bound],events⟩

def world (h : Store) : GeneratorMeta.World :=
  {helpers := .property
   slots := [(2,.plain),(3,.builtIn),(4,.builtIn),(5,.ctor),(6,.plain),(7,.plain)]
   heap := ⟨h.nodes,()⟩}

def deny : Calls Trace := fun _ _ _ h => (.typeError,h)

def readObject (h : Store) :=
  Objects.get deny h 9 (key "object") (.object 9) h.nodes.length

def call (o : Literal) (h : Store) (f self : V) (args : List V) : Option Answer :=
  if self = .object 2 ∧ args = [] then
    match f with
    | .object 8 => some (.normal self,mark h .inherited)
    | .object 3 => o.valueOf.map (Reply.answer (mark h .value))
    | .object 4 => o.toStringMethod.map (Reply.answer (mark h .string))
    | _ => none
  else none

def ops (o : Literal) : Conversion.Operations Trace where
  get h i k := Objects.get deny h i k (.object i) h.nodes.length
  callable _
    | .object 8 | .object 3 | .object 4 => true
    | _ => false
  call := call o

def arithmetic (o : Literal) : Objects.Compound.Arithmetic Trace :=
  ⟨ops o,Symbols.Constant.toPrimitive.id,Compound.numeric,Compound.compute⟩

def project (o : Literal) (h : Store) : Answer :=
  match o with
  | .direct p _ => (p.answer,mark h .value)
  | .both second => second.finish (mark (alloc (mark h .value)).2 .string)
  | .fallback second => second.finish (mark (mark h .inherited) .string)

end JsProof.Test262.OperatorHooks
