import Test262SmSuperProxyChainRoute

/-!
The superclass setter and getter keep the original instance receiver. An incorrect start at child.prototype would trigger both poison traps. The later static call first forwards a write through the proxy and then invokes the newly installed getter with the child class.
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
def missing : V := .object 17
def changed (p : Claims) := (done p).setNode 9 (empty.put (key "get") (.fresh (.object 6)))
def reset (p : Claims) := (changed p).setNode 15 (childStatic.put called (.fresh (flag false)))
def finished (p : Claims) : State :=
  let h := (reset p).setNode 15 (childStatic.put called (.fresh (flag true)))
  {h with extra:=⟨flag true,flag true,[.written (text p.sending),.loaded,.triggered]⟩}

structure InstanceSteps (p : Claims) : Prop where
  before : Created
  changes : Attached
  route : Dispatch initial 11 7 17 21
  findsSet : Get closed initial 18 (key "set") (.object 18) 1 (.normal (.object 20),initial)
  hookSet : (traps p).write initial 20 18 0 prop (text p.sending) missing =
    (.normal true,sent p)
  targetSet : Proxies.honorsWrite (text p.sending) ((root 2 4).own prop) = true
  assigned : assign p initial 11 17 (text p.sending) = some (.normal true,sent p)
  setter : (sent p).extra.setter = flag true ∧ (sent p).extra.getter = .undef
  again : Dispatch (sent p) 11 7 17 21
  findsGet : Get closed (sent p) 18 (key "get") (.object 18) 1 (.normal (.object 19),sent p)
  hookGet : (traps p).read (sent p) 19 18 0 prop missing = (.normal (text p.received),done p)
  targetGet : Proxies.honorsRead (text p.received) ((root 2 4).own prop) = true
  read : retrieve p (sent p) 11 17 = some (.normal (text p.received),done p)
  getter : (done p).extra.getter = flag true
  untouched : (done p).nodes = initial.nodes
  poisonRead : readVia p initial 14 prop missing = some (.throwValue (text p.rejectRead),initial)
  poisonWrite : writeVia p initial 14 prop (text p.sending) missing =
    some (.throwValue (text p.rejectWrite),initial)

theorem instance_steps (p) : InstanceSteps p :=
  let one : Dispatch initial 11 7 17 21 := ⟨rfl,seek_iff.mp rfl⟩
  let two : Dispatch (sent p) 11 7 17 21 := ⟨rfl,seek_iff.mp rfl⟩
  ⟨created,attached,one,get_iff.mpr rfl,rfl,rfl,
    (reached one p (text p.sending)).1.trans rfl,⟨rfl,rfl⟩,two,get_iff.mpr rfl,rfl,rfl,
    (reached two p .undef).2.trans rfl,rfl,rfl,rfl,rfl⟩

structure StaticSteps (p : Claims) : Prop where
  before : Get closed (done p) 9 (key "get") (.object 9) 2 (.normal .undef,done p)
  late : Objects.Set closed (done p) 9 (key "get") (.object 6) (.object 9) 2
    (.normal true,changed p)
  method : Get closed (changed p) 15 (key "testStaticLookups") (.object 15) 1
    (.normal (.object 16),changed p)
  resetPath : Reaches (changed p) called 4 15 10
  noTrap : Get closed (changed p) 9 (key "set") (.object 9) 2 (.normal .undef,changed p)
  resetReceiver : Objects.Set closed (changed p) 8 called (flag false) (.object 15) 3
    (.normal true,reset p)
  resetStep : writeVia p (changed p) 15 called (flag false) (.object 15) =
    some (.normal true,reset p)
  route : Dispatch (reset p) 15 12 15 10
  lateGet : Get closed (reset p) 9 (key "get") (.object 9) 1 (.normal (.object 6),reset p)
  hook : (traps p).read (reset p) 6 9 8 prop (.object 15) = (.normal .undef,finished p)
  actual : retrieve p (reset p) 15 15 = some (.normal .undef,finished p)
  post : Get closed (finished p) 15 called (.object 15) 1 (.normal (flag true),finished p)
  log : (finished p).extra.events = [.written (text p.sending),.loaded,.triggered]

theorem static_steps (p) : StaticSteps p :=
  let step : Dispatch (reset p) 15 12 15 10 := ⟨rfl,seek_iff.mp rfl⟩
  ⟨get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,seek_iff.mp rfl,get_iff.mpr rfl,
    set_iff.mpr rfl,rfl,step,get_iff.mpr rfl,rfl,(reached step p .undef).2.trans rfl,get_iff.mpr rfl,rfl⟩

end JsProof.Test262.SmSuperProxyChain
