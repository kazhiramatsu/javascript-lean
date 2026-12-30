import Test262RegExpTraceMonitor

/-! The result proxy has a dense array target. A finite accessor view
routes the only keys read by the two algorithms through Proxy.[[Get]],
including its post-trap invariant check. Its callback tags are internal
labels, never values exposed to the script. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)

def targetArray (m : Match) : Object :=
  let a := Arrays.build (some arrayProto) m.values.length
    (m.values.map fun s => some (str s))
  match m.index with
  | none => a
  | some n => a.put (key "index") (.fresh (num n))

def via (f : Nat) := Descriptor.accessor (some f) none true true

def face (n : Nat) : Object :=
  {properties := [(lengthKey,via 30),(key "index",via 31),(key "groups",via 32)] ++
    (List.range n).map (fun i => (indexKey i,via (33+i)))}

def linked (h : World) (i : ObjectId) : Proxies.Link :=
  if (h.extra.proxies.lookup i).isSome then .live (i+1) (i+2) else .ordinary

def attach (m : Match) (h : World) : Objects.Value × World :=
  let (i,t) := h.allocate (face m.values.length)
  let u := (t.allocate (targetArray m)).2
  let handler := (u.allocate {
    prototype := some 0
    properties := [(key "get",.fresh (.object (i+3)))]}).2
  let v := (handler.allocate {prototype := some 0}).2
  (.object i,{v with extra.proxies := (i,m)::h.extra.proxies})

def readPlain (h : World) (i : ObjectId) (k : Key) : Outcome State Objects.Value :=
  (Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 4).getD (.typeError,h)

def lookupTrap (h : World) (handler : ObjectId) (m : Proxies.Method) :
    Outcome State (Option ObjectId) :=
  match m,readPlain h handler (key "get") with
  | .read,(.normal (.object f),t) => (.normal (some f),t)
  | _,_ => (.typeError,h)

def prior (es : List Event) (i : Nat) : Bool :=
  es.any fun e => match e with
    | .result origin k => origin == i && decide (k = indexKey 0)
    | _ => false

def trap (h : World) (fn handler target : ObjectId) (k : Key) (self : Objects.Value) :
    Outcome State Objects.Value :=
  match self with
  | .object i =>
    match h.extra.proxies.lookup i with
    | some m =>
      if target == i+1 && handler == i+2 && fn == i+3 then
        let t := note (.result i k) h
        match m.second with
        | some value =>
          if k = indexKey 0 ∧ prior h.extra.history i = true then (.normal (str value),t)
          else readPlain t target k
        | none => readPlain t target k
      else (.typeError,h)
    | none => (.typeError,h)
  | _ => (.typeError,h)

def proxyOps : Proxies.Hooks State :=
  {Proxies.inert with link := linked,lookup := lookupTrap,read := trap}

def direct (h : World) (i : ObjectId) (k : Key) :=
  Proxies.get proxyOps (fun _ _ _ t => (.typeError,t)) h i k (.object i)

def routed (h : World) (i : ObjectId) (k : Key) :=
  (direct h i k).getD (.typeError,h)

theorem routed_normal {h t : World} {i : ObjectId} {k : Key} {v : Objects.Value}
    (ok : routed h i k = (.normal v,t)) :
    Proxies.get proxyOps (fun _ _ _ s => (.typeError,s)) h i k (.object i) =
      some (.normal v,t) := by
  unfold routed at ok
  cases e : direct h i k with
  | none => rw [e] at ok; cases ok
  | some r => rw [e] at ok; exact e.trans (congrArg some ok)

def resolveReply (h : World) (shared : Option Objects.Value) :
    Reply → Option (Objects.Value × World)
  | .miss => some (.primitive .null,h)
  | .fresh d => some (attach d h)
  | .alias => shared.map (·,h)

def replies (shared : Option Objects.Value) (h : World) :
    List Reply → Option (List Objects.Value × World)
  | [] => some ([],h)
  | r::rs => do
    let (v,t) ← resolveReply h shared r
    let (vs,u) ← replies shared t rs
    return (v::vs,u)

theorem again (h : World) (v : Objects.Value) :
    resolveReply h (some v) .alias = some (v,h) := rfl

theorem unavailable (h : World) : resolveReply h none .alias = none := rfl

end JsProof.Test262.RegExpTrace
