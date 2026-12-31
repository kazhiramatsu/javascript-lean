import Test262FunctionProxyMetadata
import ObjectProxyInvoke
import ObjectClassConstructor
import Test262MathExactCompute
import ObjectArrayOf
import ObjectArrayLiteralIterator

/-! Create one bound method, one proxy around a separate bound method, and one bound proxy. The hidden target and the accessor-free handler identities are all distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

open FunctionProxyMetadata (base noCall)

def sine : Object := {prototype:=some 1,properties:=[
  (lengthKey,BoundProperties.length 1),(nameKey,BoundProperties.name (ascii "sin"))]}
def math : Object :=
  {prototype:=some 0,properties:=[(key "sin",FunctionSurface.intrinsic 5)]}
def originals : Store := ⟨base ++ [sine,math],()⟩
def wrapper := BoundProperties.make (some 1) 1 0 (ascii "sin")
def handler : Object := {prototype:=some 0}

def one := (originals.allocate wrapper).2
def two := (one.allocate wrapper).2
def both : Store := ⟨two.nodes ++ [handler,{},handler,{}],()⟩
def ready := (both.allocate wrapper).2

def links : Proxies.Forward.Links Unit
  | _,10 => .live 8 9
  | _,12 => .live 5 11
  | _,_ => .ordinary

def eligible (_ : Store) (i : Nat) :=
  decide (1 ≤ i ∧ i ≤ 13 ∧ i ≠ 6 ∧ i ≠ 9 ∧ i ≠ 11)

def lookup (s : String) := Proxies.Forward.ordinaryLookup noCall eligible (key s)
def proxy : Proxies.Hooks Unit :=
  {Proxies.inert with
    link := links
    lookup := fun h owner method =>
      match method with
      | .own => (lookup "getOwnPropertyDescriptor" h owner).getD (.typeError,h)
      | .read => (lookup "get" h owner).getD (.typeError,h)
      | _ => (.typeError,h)}

def operations : BoundTransport.Ops Unit where
  proto := Proxies.Forward.through links (lookup "getPrototypeOf")
    (fun h i => do return (.normal (← h.node i).prototype,h)) (fun _ _ _ _ => none) 2
  proxy := proxy
  call := noCall

end JsProof.Test262.FunctionBoundFactory
