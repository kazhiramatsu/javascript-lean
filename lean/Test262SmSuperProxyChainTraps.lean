import Test262SmSuperProxyChainConstruct

/-!
A distinct exotic prototype terminates the OrdinarySetPrototypeOf cycle walk. The projected lexical flags and event log accompany real heap transitions. Only calls with checked receivers select the successful handler bodies.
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
def handler (read write : Nat) : Object :=
  {prototype:=some 0,properties:=[(key "get",.fresh (.object read)),(key "set",.fresh (.object write))]}
def a := stack born [handler 19 20,fn 1 "get" 3,fn 1 "set" 4,{}]
def first := a.setNode 7 (TargetSuper.proto (some 21) 8)
def b := stack first [handler 23 24,fn 1 "get" 0,fn 1 "set" 0,{}]
def ready := b.setNode 14 (TargetSuper.proto (some 25) 15)
def prop := key "prop"
def called := key "called"
def text (s : Text) : V := .primitive (.text s)

structure Attached : Prop where
  firstLive : links a 21 = .live 0 18
  first : Prototypes.attach links a 7 21 = some first
  secondLive : links b 25 = .live 11 22
  second : Prototypes.attach links b 14 25 = some ready
  effect : ready.node 7 = some (TargetSuper.proto (some 21) 8)
  ignored : ready.node 14 = some (TargetSuper.proto (some 25) 15)
  instanceMethod : Finds ready 17 "testSuperInProxy" 13 2

theorem attached : Attached :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩

inductive Event where
  | written (actual : V)
  | loaded
  | triggered

structure Flags where
  setter : V := .undef
  getter : V := .undef
  events : List Event := []

abbrev State := Heap Flags
def initial : State := ⟨ready.nodes,{}⟩
def afterSet (v : V) : Flags := ⟨flag true,.undef,[.written v]⟩
def afterGet (v : V) : Flags := ⟨flag true,flag true,[.written v,.loaded]⟩
def sent (p : Claims) : State := { initial with extra:=afterSet (text p.sending) }
def done (p : Claims) : State := { initial with extra:=afterGet (text p.sending) }

def closed : Objects.Calls Flags := fun _ _ _ h => (.typeError,h)
def change (h : State) (v : V) :=
  Objects.set closed h 15 called v (.object 15) 1

def onGet (p : Claims) (h : State) (f owner target : Nat) (k : Key) (recv : V) :
    Outcome Flags V :=
  if k = prop then
    match f,owner,target,recv with
    | 19,18,0,.object 17 => (.normal (text p.received),{h with extra:=
      {h.extra with getter:=flag true, events:=h.extra.events ++ [.loaded]}})
    | 23,22,11,_ => (.throwValue (text p.rejectRead),h)
    | 6,9,8,.object 15 =>
      match change h (flag true) with
      | some (.normal true,t) => (.normal .undef,{t with extra:=
        {t.extra with events:=t.extra.events ++ [.triggered]}})
      | _ => (.typeError,h)
    | _,_,_,_ => (.typeError,h)
  else (.typeError,h)

def onSet (p : Claims) (h : State) (f owner target : Nat) (k : Key) (value recv : V) :
    Outcome Flags Bool :=
  if k = prop then
    match f,owner,target,recv with
    | 20,18,0,.object 17 => (.normal true,{h with extra:=
      {h.extra with setter:=flag true,events:=h.extra.events ++ [.written value]}})
    | 24,22,11,_ => (.throwValue (text p.rejectWrite),h)
    | _,_,_,_ => (.typeError,h)
  else (.typeError,h)

def applyHandler (h : State) (i : Nat) (name : String) :=
  (Forward.ordinaryLookup closed enabled (key name) h i).getD (.typeError,h)

def traps (p : Claims) : Proxies.Hooks Flags :=
  { Proxies.inert with
    link:=links
    lookup:=fun h i m => match m with
                          | .read => applyHandler h i "get"
                          | .write => applyHandler h i "set"
                          | _ => (.typeError,h)
    read:=onGet p
    write:=onSet p }

end JsProof.Test262.SmSuperProxyChain
