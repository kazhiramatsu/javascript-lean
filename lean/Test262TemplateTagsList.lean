import Test262TemplateTagsActual

/-!
Ordinary and factory-returned tags. The asserted arguments share the actual data binding, preserving object and function identity. The last value is the result of the zero-argument call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTags
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open TemplateSteps (collect collect_iff Collected)

namespace Arguments

structure Probe where
  factory : Bool
  code : Code
  arity : Nat
  calls : Nat
  deriving Lean.ToExpr

structure Script where
  number : Nat
  text : Text
  result : Text
  returned : Text
  simple : Probe
  many : Probe
  deriving Lean.ToExpr

def declared : Object :=
  VariableHoist.allocate false (["fn","number","string","object","calls"].map key)

def ordinary := FunctionNew.ordinary ArrowBindings.initial "fn" 0
def initial : State := ⟨(ordinary.2.allocate {prototype := some 0}).2,[]⟩

theorem installed :
    ordinary.1 = 6 ∧ initial.heap.node 6 = some (FunctionNew.ordinaryFunction "fn" 0 5) ∧
    initial.heap.node 7 = some {prototype := some 0} ∧ 6 ≠ (7 : Nat) :=
  ⟨rfl,rfl,rfl,by decide⟩

def beginScript (p : Script) : Option Object := do
  let g ← assign declared "fn" (.object ordinary.1)
  let g ← assign g "number" (num p.number)
  let g ← assign g "string" (.primitive (.text p.text))
  assign g "object" (.object 7)

def reset (g : Object) := assign g "calls" (num 0)

def increment (g : Object) : Option Object := do
  guard (global g "calls" = some (num 0))
  assign g "calls" (num (0+1))

theorem increment_iff : increment g = some u ↔
    global g "calls" = some (num 0) ∧ assign g "calls" (num 1) = some u := by
  constructor
  · intro ok
    obtain ⟨_,zero,one⟩ := unpack ok
    exact ⟨allowed zero,one⟩
  · rintro ⟨zero,one⟩
    exact repack (permit zero) one

/-- A function expression used as the tag allocates one function.
The factory call creates the outer function and then its returned tag. -/
def owner (w : State) (p : Probe) :=
  if p.factory then (closure w "" 0).2 else w

def formals (many : Bool) :=
  if many then ["site","n","s","o","f","r"] else []

def target (w : State) (p : Probe) (many : Bool) :=
  closure (owner w p) "" (formals many).length

theorem prepared (w p many) :
    Advance w (target w p many).2 ∧
    (target w p many).2.heap.node (target w p many).1 =
      some (FunctionNew.ordinaryFunction "" (formals many).length (owner w p).heap.nodes.length) := by
  have prep : Advance w (owner w p) := by
    unfold owner
    split
    · exact (allocated _ _ _).1
    · exact Advance.refl _
  have made := allocated (owner w p) "" (formals many).length
  exact ⟨prep.trans made.1,made.2.2⟩

def compare (bindings : FunctionReturn.Env) (g : Object) (x y : String) : Option Unit := do
  let actual ← fetch x bindings
  guard (global g y = some actual)

def checkFormals (g : Object) (expected : Text) (a : Application) : Option Unit := do
  let names := initializeNames (formals true) a.actual
  compare names g "n" "number"
  compare names g "s" "string"
  compare names g "o" "object"
  compare names g "f" "fn"
  guard (fetch "r" names = some (Objects.Value.primitive (.text expected)))

def Agrees (bindings : FunctionReturn.Env) (g : Object) (x y : String) :=
  ∃ v, fetch x bindings = some v ∧ global g y = some v

theorem compare_iff : compare names g x y = some () ↔ Agrees names g x y := by
  constructor
  · intro ok
    obtain ⟨v,hit,read⟩ := unpack ok
    exact ⟨v,hit,allowed read⟩
  · rintro ⟨v,hit,read⟩
    exact repack hit (permit read)

structure Bound (g : Object) (expected : Text) (a : Application) : Prop where
  n : Agrees (initializeNames (formals true) a.actual) g "n" "number"
  s : Agrees (initializeNames (formals true) a.actual) g "s" "string"
  o : Agrees (initializeNames (formals true) a.actual) g "o" "object"
  f : Agrees (initializeNames (formals true) a.actual) g "f" "fn"
  r : fetch "r" (initializeNames (formals true) a.actual) = some (.primitive (.text expected))

theorem checkFormals_iff : checkFormals g expected a = some () ↔ Bound g expected a := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,n,ok⟩ := unpack ok
    obtain ⟨⟨⟩,s,ok⟩ := unpack ok
    obtain ⟨⟨⟩,o,ok⟩ := unpack ok
    obtain ⟨⟨⟩,f,ok⟩ := unpack ok
    exact ⟨compare_iff.mp n,compare_iff.mp s,compare_iff.mp o,compare_iff.mp f,allowed ok⟩
  · intro ok
    exact repack (compare_iff.mpr ok.n) (repack (compare_iff.mpr ok.s)
      (repack (compare_iff.mpr ok.o) (repack (compare_iff.mpr ok.f) (permit ok.r))))

end Arguments

end JsProof.Test262.TemplateTags
