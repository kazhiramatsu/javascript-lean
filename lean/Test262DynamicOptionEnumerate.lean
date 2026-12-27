import Test262DynamicOptionSyntax

/-!
Use the existing enumerable-entries operation, including abrupt descriptor or value lookup and the Proxy ownKeys checks. Its private final array is an implementation representation of the spec list. It cannot escape to any user call. The accepted grammar has at most one enumerable string entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption
open Values
open Objects (Descriptor Key ObjectId)
open Objects.Proxies (Hooks Report)
open Objects.Enumerate (Trace)

def Trap.keys (t : Trap) (h : Heap) : Objects.Outcome Log (List Key) :=
  match t with
  | .abrupt => (.throwValue thrown,note h .keys)
  | .filtered => (.normal [.symbol 0,hiddenKey,absentKey],note h .keys)
  | .json => (.normal [typeKey],note h .keys)

def Trap.own (t : Trap) (k : Key) : Report :=
  match t with
  | .filtered =>
    if k = hiddenKey then .full (.data .undef false false true)
    else if k = .symbol 0 then .full (.data .undef false true true)
    else .missing
  | .json => .full (.data DynamicOption.json false true true)
  | .abrupt => .invalid

def Trap.read (t : Trap) (k : Key) (h : Heap) : Objects.Outcome Log Objects.Value :=
  match t with
  | .filtered => (.throwValue (.object 9),note h (.read k))
  | .json => (.normal DynamicOption.json,note h (.read k))
  | .abrupt => (.typeError,h)

def Trap.hooks (t : Trap) : Hooks Log :=
  {Objects.Proxies.inert with
    link := fun _ i => if i = 1 then .live 2 3 else .ordinary
    lookup := fun h _ method =>
      match method with
      | .keys => (.normal (some 10),h)
      | .own => (.normal (if t = .abrupt then none else some 11),h)
      | .read => (.normal (if t = .abrupt then none else some 12),h)
      | _ => (.normal none,h)
    keys := fun h _ _ _ => t.keys h
    own := fun h _ _ _ k => (.normal (t.own k),note h (.descriptor k))
    read := fun h _ _ _ k _ => t.read k h}

def hooks : Options → Hooks Log
  | .proxy trap => trap.hooks
  | _ => Objects.Proxies.inert

def factory : Objects.Arrays.Factory Log := ⟨none,fun _ log => log⟩

def ops (o : Options) := Objects.Enumerate.proxied factory (hooks o) getter

def entries (o : Options) (h : Heap) (id : Nat) :=
  Objects.Enumerate.run (ops o) h (.enumerable .entries) (.object id)

theorem enumerated {o h id out} (ok : entries o h id = some out) :
    Objects.Enumerate.Enumerates (ops o) h (.enumerable .entries) (.object id) out :=
  Objects.Enumerate.run_iff.mp ok

theorem trap_throw (h : Heap) :
    entries (.proxy .abrupt) h 1 =
      some ⟨.throwValue thrown,note h .keys,[.effect (.keys 1 (.throwValue thrown))]⟩ := by
  have step : Objects.Enumerate.Trapped (hooks (.proxy .abrupt)) h h 1 2 3 10 :=
    ⟨rfl,rfl,rfl⟩
  exact Objects.Enumerate.Trapped.abrupt factory getter Objects.Assign.noBox
    (.enumerable .entries) step rfl

def indexed (h : Heap) (id i : Nat) : Option Objects.Value := do
  let (.normal v,_) ← read h id (Objects.Assign.indexKey i) | none
  return v

def length (h : Heap) (id : Nat) : Option Nat := do
  let o ← h.node id
  let (n,_) ← Objects.Arrays.lengthOf o
  return n

abbrev Entry := Text × Objects.Value

def unpack (h : Heap) (id : Nat) : Option (List Entry) := do
  let n ← length h id
  if n = 0 then return []
  guard (n = 1)
  let .object pair ← indexed h id 0 | none
  guard (length h pair = some 2)
  let .primitive (.text key) ← indexed h pair 0 | none
  return [(key,← indexed h pair 1)]

end JsProof.Test262.DynamicOption
