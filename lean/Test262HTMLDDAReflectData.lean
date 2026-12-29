import Test262HTMLDDAReflectDefine

/-! The descriptor comparison observes the four own enumerable
fields of a materialized data descriptor. The array comparison uses
the dense, primitive-only branch of deepEqual.js. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V key num flag)
open Properties (Fields)

def descriptor (h : World) (k : Key) : Option Fields := do
  let .data v w e c ← (← h.node target).own k | none
  return .full (.data v w e c)

theorem materialized (v : V) (w e c : Bool) :
    let o := ProxyCall.descriptorObject (.full (.data v w e c))
    o.own (key "value") = some (.fresh v) ∧
    o.own (key "writable") = some (.fresh (flag w)) ∧
    o.own (key "enumerable") = some (.fresh (flag e)) ∧
    o.own (key "configurable") = some (.fresh (flag c)) ∧
    o.properties.length = 4 := ⟨rfl,rfl,rfl,rfl,rfl⟩

def data (v w : V) : Option Replies := do
  let (a,h) ← write (realm plain) (xKey,valueField v)
  let x ← loadValue h target xKey
  let d ← descriptor h xKey
  let (b,t) ← write h (symKey,valueField w)
  let y ← loadValue t target symKey
  return [a,.scalar x,.descriptor d,b,.scalar y]

def Data (v w : V) (rs : Replies) : Prop :=
  ∃ a h x d b t y, Written (realm plain) (xKey,valueField v) a h ∧
    loadValue h target xKey = some x ∧ descriptor h xKey = some d ∧
    Written h (symKey,valueField w) b t ∧ loadValue t target symKey = some y ∧
    rs = [a,.scalar x,.descriptor d,b,.scalar y]

theorem read_data {v w rs} (ok : data v w = some rs) : Data v w rs := by
  unfold data at ok
  obtain ⟨⟨a,h⟩,aw,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,ax,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨d,ad,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨b,t⟩,bw,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨y,byy,r⟩ := Assign.bind_some_iff.mp r
  cases r
  exact ⟨a,h,x,d,b,t,y,write_sound aw,ax,ad,write_sound bw,byy,rfl⟩

def dense (o : Object) : Option (List V) := do
  let (n,_) ← Arrays.lengthOf o
  guard (n ≤ 64)
  (List.range n).mapM fun i => do
    let .data v .. ← o.own (Assign.indexKey i) | none
    return v

def resize (xs : List V) (n : Nat) : Option Replies := do
  let o ← Arrays.literal (some root) (xs.map some)
  let (.normal d,_) ← convert (realm o (literal (valueField (num n)))) | none
  let some (.primitive (.number v)) := d.value | none
  let (ok,t) ← Arrays.fromNumber o xs.length true d v
  return [status ok,.dense (← dense t)]

def Resized (xs : List V) (n : Nat) (rs : Replies) :=
  ∃ o d u v ok t ys, Arrays.literal (some root) (xs.map some) = some o ∧
    Arrays.lengthOf o = some ((xs.map some).length,true) ∧
    Converted (realm o (literal (valueField (num n)))) u d ∧
    d.value = some (.primitive (.number v)) ∧
    Arrays.fromNumber o xs.length true d v = some (ok,t) ∧
    dense t = some ys ∧ rs = [status ok,.dense ys]

theorem read_array {xs n rs} (ok : resize xs n = some rs) : Resized xs n rs := by
  unfold resize at ok
  obtain ⟨o,init,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,converted,r⟩ := Assign.bind_some_iff.mp r
  cases c with
  | normal d =>
    dsimp only at r
    split at r
    next v hit =>
      obtain ⟨⟨b,t⟩,ran,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨ys,got,r⟩ := Assign.bind_some_iff.mp r
      cases r
      exact ⟨o,d,u,v,b,t,ys,init,(Arrays.literal_length init).1,
        converts converted,hit,ran,got,rfl⟩
    · cases r
  | _ => cases r

end JsProof.Test262.HTMLDDAReflect
