import Test262ReferencePrimitiveRealm

/-!
Proxy installation uses the fresh-exotic-head branch of OrdinarySetPrototypeOf. The write trap increments its own global counter and records the original key, value and receiver. Inert hook results and malformed callbacks cannot witness accepted executions, which require normal true, the matching registration and one observed counter write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)

def count (h : Heap) (f : Family) : Option V := do
  let (.normal x,_) ← Objects.get inert h 5 (key f.counter) (.object 5) 1 | none
  pure x

def register (h : Heap) (kind : Family) : Register :=
  let i := h.nodes.length
  ⟨kind,i,i+1,i+2,i+3⟩

def handlerNode (r : Register) : Object :=
  {prototype := some 0, properties := [(key "set",.fresh (.object r.setter))]}

/-- Targets, trap functions, handlers and proxies are created in the
calling realm, even when the assignment runs in another realm. -/
def allocate (h : Heap) (kind : Family) : Heap :=
  let r := register h kind
  let target := (h.allocate (plain false)).2
  let fn := (target.allocate (GeneratorMeta.fn 12 "set" 0)).2
  let handler := (fn.allocate (handlerNode r)).2
  let proxy := (handler.allocate {}).2
  {proxy with extra := {h.extra with links := r::h.extra.links}}

def byProxy (i : Nat) : List Register → Option Register
  | [] => none
  | r::rows => if i = r.proxy then some r else byProxy i rows

def link (h : Heap) (i : Nat) : Proxies.Link :=
  match byProxy i h.extra.links with
  | some r => .live r.target r.handler
  | none => .ordinary

def lookup (h : Heap) (i : ObjectId) : Proxies.Method → Outcome Memory (Option ObjectId)
  | .write =>
    match Objects.get inert h i (key "set") (.object i) 1 with
    | some (.normal (.object f),t) => (.normal (some f),t)
    | _ => (.normal none,h)
  | _ => (.normal none,h)

def choose (setter handler target : Nat) : List Register → Option Register
  | [] => none
  | r::rows => if setter = r.setter ∧ handler = r.handler ∧ target = r.target then
      some r else choose setter handler target rows

def bump (h : Heap) (r : Register) (k : Key) (value receiver : V) : Option Heap := do
  let .primitive (.number n) ← count h r.kind | none
  let next ← sum n (.ofNat 1)
  let (.normal true,t) ← Objects.set inert h 5 (key r.kind.counter)
    (.primitive (.number next)) (.object 5) 1 | none
  pure {t with extra := {t.extra with events := ⟨r,k,value,receiver⟩ :: t.extra.events}}

def write (h : Heap) (setter handler target : Nat) (k : Key) (v receiver : V) :
    Outcome Memory Bool :=
  match choose setter handler target h.extra.links with
  | some r =>
    match bump h r k v receiver with
    | some after => (.normal true,after)
    | none => (.typeError,h)
  | none => (.typeError,h)

def hooks : Proxies.Hooks Memory :=
  {Proxies.inert with link,lookup,write}

def install (remote : Bool) (f : Family) (h : Heap) : Option Heap := do
  let s := allocate h f
  let r := register h f
  let (.normal true,t) ← Objects.set inert s 5 (key "spy") (.object r.proxy) (.object 5) 1 | none
  Prototypes.attach link t (proto remote f) r.proxy

theorem installed {remote f h t} (ok : install remote f h = some t) :
    let r := register h f
    ∃ u old, Objects.set inert (allocate h f) 5 (key "spy") (.object r.proxy) (.object 5) 1 =
      some (.normal true,u) ∧ u.node (proto remote f) = some old ∧
      link u (proto remote f) = .ordinary ∧
      link u r.proxy ≠ .ordinary ∧
      t.node (proto remote f) = some {old with prototype := some r.proxy} ∧
      ∀ j, j ≠ proto remote f → t.node j = u.node j := by
  obtain ⟨⟨result,u⟩,put,seen⟩ := unpack ok
  cases result with
  | normal b =>
    cases b with
    | false => cases seen
    | true =>
      obtain ⟨old,_,found,_,proto,live,_,_,_,_,hit,others⟩ := Prototypes.attached seen
      exact ⟨u,old,put,found,proto,live,hit,others⟩
  | _ => cases seen

theorem more (h : Heap) (f : Family) :
    let r := register h f
    let t := allocate h f
    t.node r.target = some (plain false) ∧
    t.node r.handler = some (handlerNode r) ∧
    link t r.proxy = .live r.target r.handler ∧
    h.node r.target = none := by
  have a := h.node_allocate (plain false)
  have c := ((h.allocate (plain false)).2.allocate (GeneratorMeta.fn 12 "set" 0)).2.node_allocate
    (handlerNode (register h f))
  refine ⟨Heap.allocate_preserves (Heap.allocate_preserves
    (Heap.allocate_preserves a (GeneratorMeta.fn 12 "set" 0)) (handlerNode (register h f))) {},
    ?_,?_,h.allocate_fresh (plain false)⟩
  · have slot : (((h.allocate (plain false)).2.allocate (GeneratorMeta.fn 12 "set" 0)).2.allocate
        (handlerNode (register h f))).1 = (register h f).handler := by
      simp only [Objects.Heap.allocate,List.length_append,register];rfl
    rw [slot] at c
    exact Heap.allocate_preserves c {}
  · change (match byProxy (register h f).proxy (register h f::h.extra.links) with
      | some r => Proxies.Link.live r.target r.handler | none => .ordinary) = _
    rw [byProxy,ite_eq_left rfl]

end JsProof.Test262.ReferencePrimitive
