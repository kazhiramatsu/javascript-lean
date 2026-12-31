import Test262SmSuperProxyChainRead
import ObjectProxyQueries
import ObjectProxyInvoke
import ObjectPrototypeExotic
import ObjectProxySet

/-!
Before any handler mutation a live proxy inherits the base's prototype without invoking a trap. The proxy also forwards explicit construction to the original base while preserving the mid class as newTarget.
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
def links {S} : Forward.Links S := fun h i =>
  if i < h.nodes.length then
    match i with
    | 10 => .live 8 9
    | 21 => .live 0 18
    | 25 => .live 11 22
    | 29 => .live 26 28
    | _ => .ordinary
  else .ordinary

def enabled {S} : Forward.Enabled S := fun _ i =>
  i == 6 || i == 19 || i == 20 || i == 23 || i == 24

def lookup (name : String) := Forward.ordinaryLookup deny enabled (key name)
def query : Forward.Queries Unit where
  links := links
  readMethod := lookup "get"
  hasMethod _ _ := none
  accessors := deny
  trap _ _ _ _ := none

def root (ctor has : Nat) : Object :=
  {properties:=[hidden "constructor" (.object ctor) true,
    hidden "hasOwnProperty" (.object has) true]}
def realm := ((FunctionNew.start.setNode 0 (root 2 4)).allocate (fn 1 "hasOwnProperty" 1)).2
def declared := (FunctionNew.ordinary realm "midGet" 3).2
def parent := TargetSuper.fresh TargetSuper.origin "base" 0 declared
def empty := SmSuperDelete.receiver 0
def hosted := stack parent [empty,{}]
def mid0 := TargetSuper.fresh ⟨10,some 7⟩ "mid" 0 hosted
def midProto := putMethod (TargetSuper.proto (some 7) 12) "testSuperInProxy" 13
def mid := stack hosted [midProto,TargetSuper.constructor "mid" 0 10 11,fn 1 "testSuperInProxy" 0]
def child0 := TargetSuper.fresh ⟨12,some 11⟩ "child" 0 mid
def childStatic := putMethod (TargetSuper.constructor "child" 0 12 14) "testStaticLookups" 16
def child := stack mid [TargetSuper.proto (some 11) 15,childStatic,fn 1 "testStaticLookups" 0]
def born := enter child 11

def heritage (h : Store) (i : Nat) := Forward.read query (key "prototype") (.object i) 2 h i
def proxyHeritage := ClassDefinition.Callable.ops (.proxy .ordinary) 10 1 heritage

def machine : Forward.Machine Unit where
  links := links
  getApply _ _ := none
  getConstruct := lookup "construct"
  call _ _ _ _ := none
  build h f xs n := do
    guard (f = 8 ∧ xs = [])
    let (.normal (.object i),t) ← FunctionNew.Base.construct deny FunctionNew.noop 0 n
      h.nodes.length h | none
    pure (.normal i,t)
  trap _ _ _ _ := none
  arrayPrototype := 0

def build : TargetSuper.Build := fun h f xs n => do
  let (.normal i,t) ← Forward.construct machine 2 h f xs n | none
  pure (i,t)

structure Created : Prop where
  defined : declared.node 6 = some (FunctionNew.ordinaryFunction "midGet" 3 5)
  attached : links hosted 10 = .live 8 9
  constructor : ClassDefinition.Constructible (.proxy .ordinary)
  before : Get deny hosted 9 (key "get") (.object 9) 2 (.normal .undef,hosted)
  inherited : ClassDefinition.Selected proxyHeritage hosted (.object 10) (.normal ⟨10,some 7⟩,hosted)
  forwarded : heritage hosted 10 = some (.normal (.object 7),hosted)
  install : Creates mid0 11 (TargetSuper.proto (some 7) 12) "testSuperInProxy" 0 mid
  subclass : TargetSuper.extendsFrom mid 12 11
  staticMethod : Creates child0 15 (TargetSuper.constructor "child" 0 12 14)
    "testStaticLookups" 0 child
  absent : Get deny child 9 (key "construct") (.object 9) 2 (.normal .undef,child)
  passed : Forward.construct machine 2 child 10 [] 12 = Forward.construct machine 1 child 8 [] 12
  constructed : TargetSuper.Ran 12 10 (TargetSuper.args []) build 12 ⟨child,none⟩
    (.normal 17,⟨born,some 17⟩)
  base : FunctionNew.Base.Constructed deny FunctionNew.noop 0 12 child.nodes.length child
    (.normal (.object 17),born)
  receiver : born.node 17 = some (SmSuperDelete.receiver 11)

theorem created : Created :=
  ⟨rfl,rfl,.proxy .ordinary,get_iff.mpr rfl,ClassDefinition.select_iff.mp rfl,rfl,
    creates rfl rfl rfl rfl,TargetSuper.heritage rfl,creates rfl rfl rfl rfl,get_iff.mpr rfl,
    Forward.forward_construct rfl rfl,TargetSuper.super_enter rfl rfl rfl rfl,
    FunctionNew.Base.construct_iff.mp rfl,rfl⟩

end JsProof.Test262.SmSuperProxyChain
