import Test262RegExpTraceProxy

/-! Reset the local cells, retaining the shared monitored prototype.
An exec callback post-increments n before the indexed [[Get]]. The
lastIndex reader sees that new index. The matcher setter only observes
its argument and does not mutate the input's lastIndexResult array. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)

def initial (source : Input) (receiver : Object) : World :=
  let indexes := source.recorded.map (fun n => n.map num)
  let list := Arrays.build (some arrayProto) indexes.length indexes
  let nodes := [{},monitored,receiver,{}, {},{},list,{}] ++
    List.replicate 20 ({prototype := some 0} : Object)
  ⟨nodes,{flags := source.flags}⟩

def setup (source : Input) (receiver : Object) : Option World := do
  let base := initial source receiver
  let (alias,env) := match source.shared with
    | none => (none,base)
    | some entry => let (v,h) := attach entry base; (some v,h)
  let (vs,t) ← replies alias env source.responses
  let a ← Arrays.literal (some arrayProto) (vs.map some)
  return t.setNode results a

def flagsKey := Strings.Protocol.flags

def observeCursor (h : World) : Outcome State Objects.Value :=
  readPlain (note .last h) positions (indexKey h.extra.n)

def cursorFields : List (Key × Descriptor) :=
  [(RegExpExec.lastKey,.accessor (some 9) (some 10) true true),
   (flagsKey,via 8),(RegExpExec.execKey,via 11)]

def getter : Calls State := fun f self args h =>
  match self,args with
  | .object i,[] =>
    if (h.extra.proxies.lookup i).isSome then
      if f = 30 then routed h i lengthKey
      else if f = 31 then routed h i (key "index")
      else if f = 32 then routed h i (key "groups")
      else if f ≥ 33 then routed h i (indexKey (f-33))
      else (.typeError,h)
    else match f with
    | 8 => (.normal (str (if i == splitter then h.extra.sticky else h.extra.flags)),note .flags h)
    | 9 => observeCursor h
    | 11 => (.normal (.object 14),note .exec h)
    | 12 => (.normal (.object holder),note .ctor h)
    | 13 => (.normal (.object constructorId),note .species h)
    | 15 => (.normal .undef,note .global h)
    | 16 => (.normal .undef,note .unicode h)
    | _ => (.typeError,h)
  | _,_ => (.typeError,h)

theorem length_trap {i : Nat} {h t : World} {v : Objects.Value}
    (live : (h.extra.proxies.lookup i).isSome = true)
    (ok : getter 30 (.object i) [] h = (.normal v,t)) :
    direct h i lengthKey = some (.normal v,t) := by
  unfold getter at ok
  dsimp only at ok
  rw [ite_eq_left live] at ok
  exact routed_normal ok

theorem capture_trap {i tag : Nat} {h t : World} {v : Objects.Value}
    (live : (h.extra.proxies.lookup i).isSome = true)
    (valid : tag ≥ 33)
    (ok : getter tag (.object i) [] h = (.normal v,t)) :
    direct h i (indexKey (tag-33)) = some (.normal v,t) := by
  have no (k : Nat) (lt : k < 33) : tag ≠ k := by
    intro yes
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt valid)) yes.symm
  unfold getter at ok
  dsimp only at ok
  rw [ite_eq_left live,ite_eq_right (no 30 (by decide)),ite_eq_right (no 31 (by decide)),
    ite_eq_right (no 32 (by decide)),ite_eq_left valid] at ok
  exact routed_normal ok

theorem index_trap {i : Nat} {h t : World} {v : Objects.Value}
    (live : (h.extra.proxies.lookup i).isSome = true)
    (ok : getter 31 (.object i) [] h = (.normal v,t)) :
    direct h i (key "index") = some (.normal v,t) := by
  unfold getter at ok
  dsimp only at ok
  rw [ite_eq_left live] at ok
  exact routed_normal ok

theorem groups_trap {i : Nat} {h t : World} {v : Objects.Value}
    (live : (h.extra.proxies.lookup i).isSome = true)
    (ok : getter 32 (.object i) [] h = (.normal v,t)) :
    direct h i (key "groups") = some (.normal v,t) := by
  unfold getter at ok
  dsimp only at ok
  rw [ite_eq_left live] at ok
  exact routed_normal ok

def nextResult (h : World) (s : Text) : Outcome State Objects.Value :=
  let t := note (.run s) h
  readPlain {t with extra.n := h.extra.n + 1} results (indexKey h.extra.n)

def call (h : World) (fn self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  match fn,self,args with
  | .object 14,.object i,[.primitive (.text s)] =>
    if i == splitter || i == original then some (nextResult h s) else none
  | _,_,_ => none

def strings : Strings.Ops State :=
  ⟨⟨NumberText.render,fun _ => none,fun _ => none⟩,
   ⟨fun h i k => Objects.get getter h i k (.object i) 4,
    fun _ v => decide (v = .object 14),call⟩,
   Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

def exec : RegExpExec.Ops State :=
  ⟨strings,getter,setter,4,fun _ _ => false,fun _ _ _ => none⟩

theorem post_increment (h : World) (s : Text) :
    nextResult h s = readPlain {(note (.run s) h) with extra.n := h.extra.n+1}
      results (indexKey h.extra.n) := rfl

theorem get_position (h : World) :
    observeCursor h = readPlain (note .last h) positions (indexKey h.extra.n) := rfl

theorem execute_body (h : World) (s : Text) :
    call h (.object 14) (.object splitter) [str s] = some (nextResult h s) := rfl

end JsProof.Test262.RegExpTrace
