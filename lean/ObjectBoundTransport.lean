import ObjectBoundMetadataRules
import ObjectProxyForwardRun

/-! ECMA-262 §§10.4.1.3 and 20.2.3.2. Metadata of an already callable
target whose internal methods may be observable. HasOwnProperty and
Get are separate operations on the same target, each retaining effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundTransport
open BoundMetadata (lengthValue finish setInfo Named SetInfo)
open BoundProperties (nameKey lengthKey)
open Outcome (after Then)
variable {S : Type}

structure Ops (S : Type) where
  proto : Proxies.Direct S (Option ObjectId)
  proxy : Proxies.Hooks S
  call : Calls S

def lengthFrom (ops : Ops S) (i : ObjectId) (h : Heap S) (d : Option Descriptor) :
    Option (Outcome S Value) :=
  match d with
  | none => some (.normal .undef,h)
  | some _ => Proxies.get ops.proxy ops.call h i lengthKey (.object i)

def targetLength (ops : Ops S) (i : ObjectId) (h : Heap S) :=
  after (Proxies.own ops.proxy h i lengthKey) fun d s => lengthFrom ops i s d

def bind (ops : Ops S) (i : ObjectId) (captured : Nat) (h : Heap S) :
    Option (Outcome S ObjectId) :=
  after (ops.proto h i) fun p s =>
    let (j,t) := s.allocate {prototype := p}
    after (targetLength ops i t) fun x u => do
      let a ← setInfo u j lengthKey (lengthValue captured x)
      after (Proxies.get ops.proxy ops.call a i nameKey (.object i)) (finish j)

def OwnLength (ops : Ops S) (i : ObjectId) (h : Heap S) : Outcome S Value → Prop :=
  Then (Proxies.own ops.proxy h i lengthKey) (fun d t out =>
    match d with
    | none => out = (.normal .undef,t)
    | some _ => Proxies.get ops.proxy ops.call t i lengthKey (.object i) = some out)

def Bound (ops : Ops S) (i : ObjectId) (captured : Nat) (h : Heap S) :
    Outcome S ObjectId → Prop :=
  Then (ops.proto h i) (fun p s =>
    let (j,t) := s.allocate {prototype := p}
    Outcome.Follows (OwnLength ops i t) (fun x u out =>
      ∃ a, SetInfo u j lengthKey (lengthValue captured x) a ∧
        Then (Proxies.get ops.proxy ops.call a i nameKey (.object i)) (Named j) out))

end JsProof.Objects.BoundTransport
