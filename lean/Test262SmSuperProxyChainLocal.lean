import Test262SmSuperProxyChainInstance

/-!
A plain method can sit behind an empty proxy. Its home remains the target literal, its receiver remains the proxy, and hasOwnProperty invokes the receiver's own-property internal method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxyChain
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open Proxies
def view (p : Claims) : Store := ⟨(finished p).nodes,()⟩
def name := key "method"
def target := SmSuperDelete.Named.literal "method" 27
def targetHeap (p : Claims) := stack (view p) [target,fn 1 "method" 0]
def localHeap (p : Claims) := stack (targetHeap p) [empty,{}]

def methodHook (h : Store) (owner : Nat) (m : Proxies.Method) :=
  let name := match m with
    | .read => "get"
    | .own => "getOwnPropertyDescriptor"
    | _ => "unsupported"
  (lookup name h owner).getD (.typeError,h)
def transparent : Proxies.Hooks Unit :=
  { Proxies.inert with link:=links, lookup:=methodHook }

def preserves (h : Store) (i : Nat) := ∀ box global mode,
  ArrayCallback.BindsThis box global h mode (.object i) (.object i) h

theorem same_receiver (h i) : preserves h i := by
  intro box global mode
  cases mode with
  | true => exact .exactValue
  | false => exact .reference

def has (intrinsic : Nat) (h : Store) (f self : V) : Option (Outcome Unit V) := do
  guard (f = .object intrinsic)
  let .object i := self | none
  let (.normal d,t) ← Proxies.own transparent h i name | none
  pure (.normal (flag d.isSome),t)

def runOwn (home self intrinsic : Nat) := SuperRef.call hooks home (constant (.object self))
  (constant (str "hasOwnProperty")) (has intrinsic)

structure Local (p : Claims) : Prop where
  literal : SmSuperDelete.Named.Literal (view p) (targetHeap p) 26 "method" 0
  live : links (localHeap p) 29 = .live 26 28
  noGet : Get deny (localHeap p) 28 (key "get") (.object 28) 2 (.normal .undef,localHeap p)
  selected : Proxies.get transparent deny (localHeap p) 29 name (.object 29) =
    some (.normal (.object 27),localHeap p)
  thisBinding : preserves (localHeap p) 29
  owner : SmSuperHome.Dispatch (localHeap p) 26 0 "hasOwnProperty" 4 (.object 29)
  noOwn : Get deny (localHeap p) 28 (key "getOwnPropertyDescriptor") (.object 28) 2
    (.normal .undef,localHeap p)
  forwarded : Proxies.own transparent (localHeap p) 29 name =
    some (.normal (some (.fresh (.object 27))),localHeap p)
  checked : runOwn 26 29 4 (localHeap p) = some (.normal (flag true),localHeap p)

theorem local_steps (p : Claims) : Local p :=
  ⟨SmSuperDelete.Named.creates (view p) "method" 0,rfl,get_iff.mpr rfl,rfl,same_receiver _ _,
    dispatch (o:=target) (a:=root 2 4) rfl rfl rfl rfl _,get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.SmSuperProxyChain
