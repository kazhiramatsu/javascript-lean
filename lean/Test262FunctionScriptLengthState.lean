import Test262FunctionScriptLengthLoad

/-! Tests distinguish deletion, HasProperty, Object.prototype.hasOwnProperty, Get, and reads from the saved descriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

open FunctionSurface (erase read own has call)

def probe (s : State) : Probe → Option (V × State)
  | .length x => do
    let (i,u) ← load s x
    return (← read u.heap i lengthKey,u)
  | .own x => do
    let (i,u) ← load s x
    guard (read u.heap i (key "hasOwnProperty") == some (.object 2))
    return (flag (← own u.heap i lengthKey),u)
  | .contains x => do
    let (i,u) ← load s x
    return (flag (← has u.heap i lengthKey),u)
  | .erase x => do
    let (i,u) ← load s x
    let (b,m) ← erase u.heap i lengthKey
    return (flag b,{u with heap:=m})
  | .descriptor k => do
    let i ← s.desc
    return (← read s.heap i k.key,s)

inductive Examined (s : State) : Probe → V → State → Prop where
  | length (receiver : Loaded s x i u)
      (value : Get call u.heap i lengthKey (.object i) 4 (.normal v,u.heap)) :
      Examined s (.length x) v u
  | own (receiver : Loaded s x i u)
      (method : Get call u.heap i (key "hasOwnProperty") (.object i) 4 (.normal (.object 2),u.heap))
      (node : u.heap.node i = some obj) (bit : (obj.own lengthKey).isSome = b) :
      Examined s (.own x) (flag b) u
  | contains (receiver : Loaded s x i u)
      (path : Search u.heap i lengthKey 4 hit) (bit : hit.isSome = b) :
      Examined s (.contains x) (flag b) u
  | erase (receiver : Loaded s x i u)
      (effect : Deletion.Removed u.heap i lengthKey (.normal b,m)) :
      Examined s (.erase x) (flag b) {u with heap:=m}
  | descriptor {k : Field} (id : s.desc = some i)
      (field : Get call s.heap i k.key (.object i) 4 (.normal v,s.heap)) :
      Examined s (.descriptor k) v s

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

theorem examined {s p v t} (ok : probe s p = some (v,t)) : Examined s p v t := by
  cases p with
  | length x =>
    obtain ⟨⟨i,m⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,got,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .length (loaded recv) (FunctionSurface.read_get got)
  | own x =>
    obtain ⟨⟨i,m⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,got,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨b,atOwn,r⟩ := Assign.bind_some_iff.mp r
    cases r
    obtain ⟨obj,hit,bit⟩ := FunctionSurface.own_at atOwn
    exact .own (loaded recv) (FunctionSurface.read_get (eq_of_beq (guarded got))) hit bit
  | contains x =>
    obtain ⟨⟨i,m⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,existsAt,r⟩ := Assign.bind_some_iff.mp r
    cases r
    obtain ⟨_,hit,bit⟩ := FunctionSurface.has_search existsAt
    exact .contains (loaded recv) hit bit
  | erase x =>
    obtain ⟨⟨i,m⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,del,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .erase (loaded recv) (FunctionSurface.erased del)
  | descriptor k =>
    obtain ⟨i,id,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,got,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .descriptor id (FunctionSurface.read_get got)

end JsProof.Test262.FunctionScriptLength
