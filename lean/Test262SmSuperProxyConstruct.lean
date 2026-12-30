import Test262SmSuperProxyHook

/-!
No construct trap is present. Forward the proxy itself as newTarget, enter the derived target and propagate failure of its base's prototype read before allocation. Both default and explicit paths retain the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)
open SmSuperDispatch (Form)
open Objects.Proxies
open FunctionNew (ordinary)

-- OrdinaryCreateFromConstructor reads the proxy as newTarget. The empty
-- base body has no observable statements after allocating the receiver.
def allocate (n : Nat) (h : Store) (nt : Nat) : Option (Outcome Unit Nat) := do
  let out ← read n h nt
  out.bind fun v t =>
    let (i,u) := t.allocate (FunctionNew.Base.fresh 0 v)
    some (.normal i,u)

inductive Why where | prototype | invalid | outside

def parentOf (h : Store) (i : Nat) := (h.node i).bind Object.prototype

def ops (n i : Nat) : SuperCall.Ops Store Why Nat (List V) Nat where
  lookup h := match parentOf h i with
    | some owner => (.ok owner,h)
    | none => (.error .outside,h)
  arguments h := (.ok [],h)
  constructor owner := decide (owner = 12)
  typeError := .invalid
  construct h _ _ nt :=
    match allocate n h nt with
    | some (.typeError,t) => (.error .prototype,t)
    | some (.normal self,t) => (.ok self,t)
    | _ => (.error .outside,h)
  -- This profile stops in Construct, before any receiver is bound.
  bindThis h _ := (.error .outside,h)
  elements h _ := (.error .outside,h)

def build (n : Nat) (form : Form) : BoundForward.Build Unit := fun h i args nt => do
  let [] := args | none
  match form with
  | .explicit =>
    let (.stopped .construct .prototype,t) := SuperCall.run (ops n i) nt h | none
    pure (.typeError,t)
  | .implicit =>
    let some 12 := parentOf h i | none
    allocate n h nt

def machine (n : Nat) (form : Form) : Forward.Machine Unit where
  links := links
  getApply _ _ := none
  getConstruct := method "construct"
  call _ _ _ _ := none
  build := build n form
  trap _ _ _ _ := none
  arrayPrototype := 4

def attempt (n : Nat) (form : Form) (h : Store) (proxy : Nat) :=
  Forward.construct (machine n form) 2 h proxy [] proxy

variable {h : Store} {proxy target owner proto : Nat}

theorem Live.parent (ok : Live h proxy target owner proto) : parentOf h target = some 12 := by
  obtain ⟨o,hit,same,_⟩ := ok.targetSlot
  rw [parentOf,hit]
  exact same

theorem Live.blocked (ok : Live h proxy target owner proto) (n : Nat) :
    allocate n h proxy = some (.typeError,h) :=
  repack (ok.selected n) rfl

theorem Live.stop (ok : Live h proxy target owner proto) (n : Nat) :
    SuperCall.Evaluates (ops n target) proxy h (.stopped .construct .prototype,h) := by
  have picked : (ops n target).lookup h = (.ok 12,h) := by simp only [ops,ok.parent]
  refine .construct picked rfl rfl ?_
  simp only [ops,ok.blocked n]

theorem Live.no_receiver (ok : Live h proxy target owner proto) (n : Nat) (form : Form) :
    build n form h target [] proxy = some (.typeError,h) := by
  cases form with
  | explicit => simp only [build,(ok.stop n).run];rfl
  | implicit => simp only [build,ok.parent,ok.blocked]

theorem Live.forwarded (ok : Live h proxy target owner proto) (n : Nat) (form : Form) :
    attempt n form h proxy = build n form h target [] proxy := by
  have next := Forward.forward_construct (m:=machine n form) (args:=[]) (fuel:=1)
    (n:=proxy) ok.linked ok.absent
  rw [attempt,next,Forward.construct]
  exact Forward.only_ordinary ok.ordinary

theorem Live.failure (ok : Live h proxy target owner proto) (n : Nat) (form : Form) :
    attempt n form h proxy = some (.typeError,h) :=
  (ok.forwarded n form).trans (ok.no_receiver n form)

end JsProof.Test262.SmSuperProxy
