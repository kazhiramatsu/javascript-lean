import Test262RegExpCompileSplitSlots

/-! Both callbacks resolve the captured global and inherited method
on entry. The getter has implicit return undefined. The valueOf
method evaluates its numeric return expression after the update. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open Values (Text Number)
open StringScripts (State World proto getter)
open RegExpCompileAlias (reference Read)
open RegExpMatch (Lookup)

def methodId := RegExpSplitRealm.initial.nodes.length

def initial : World :=
  let h := RegExpSplitRealm.initial
  let base := (h.node StringFlags.prototype).getD {}
  let t := h.setNode StringFlags.prototype
    (base.put (PrimitiveHome.key "compile") (BoxedBrand.link methodId))
  (t.allocate (proto RegExpIterator.functionPrototype)).2

def method (i : ObjectId) : Lookup :=
  ⟨i,PrimitiveHome.key "compile",.object methodId⟩

theorem builtins : RegExpMatch.Resolved initial RegExpSplitRealm.definers ∧
    RegExpMatch.Resolved initial RegExpProtocol.Kind.matches.name ∧
    RegExpMatch.Resolved initial RegExpProtocol.Kind.split.loan ∧
    (method StringFlags.prototype).Read initial :=
  ⟨RegExpMatch.resolved rfl,RegExpMatch.resolved rfl,RegExpMatch.resolved rfl,Lookup.read rfl⟩

def bindings (h : World) : RegExpRecompile.Machine := ⟨h,fun _ => none⟩

inductive Callback where
  | matching
  | limit (id : ObjectId) (n : Number)

structure Site where
  name : String
  receiver : ObjectId
  fn : ObjectId
  pattern : Text
  callback : Callback

def Site.owner (x : Site) : ObjectId :=
  match x.callback with
  | .matching => x.receiver
  | .limit id _ => id

def Site.result (x : Site) : Objects.Value :=
  match x.callback with
  | .matching => .undef
  | .limit _ n => .primitive (.number n)

def Site.limit (x : Site) : Objects.Value :=
  match x.callback with
  | .matching => .undef
  | .limit id _ => .object id

def Site.scope (x : Site) : StringFlags.Scope := {slots := [(x.receiver,[])]}

def Site.invoke (x : Site) (h : World) (v : Objects.Value) (args : List Objects.Value) :
    Option World :=
  if decide (v = .object x.owner) && args.isEmpty &&
      decide (reference (bindings h) x.name = some x.receiver) && (method x.receiver).check h then
    update h x.receiver x.pattern
  else none

structure Invoked (x : Site) (h : World) (v : Objects.Value)
    (args : List Objects.Value) (t : World) : Prop where
  thisValue : v = .object x.owner
  noArguments : args = []
  captured : Read (bindings h) x.name x.receiver
  methodRead : (method x.receiver).Read h
  compiled : Updated h x.receiver x.pattern t

theorem invoked (ok : Site.invoke x h v args = some t) : Invoked x h v args t := by
  unfold Site.invoke at ok
  split at ok
  next path =>
    obtain ⟨rest,get⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨recv,found⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨self,empty⟩ := Bool.and_eq_true_iff.mp recv
    exact ⟨of_decide_eq_true self,List.isEmpty_iff.mp empty,
      RegExpCompileAlias.read (of_decide_eq_true found),Lookup.read get,updated ok⟩
  next => cases ok

def Site.getter (x : Site) : Calls State := fun fn self args h =>
  if fn = x.fn then
    match x.callback with
    | .matching =>
      match x.invoke h self args with
      | some t => (.normal .undef,t)
      | none => (.typeError,h)
    | .limit .. => (.typeError,h)
  else StringMatchIterator.native x.scope fn self args h

def Site.call (x : Site) (h : World) (fn self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let .limit .. := x.callback | none
  if fn = .object x.fn then return (.normal x.result,← x.invoke h self args)
  else none

theorem getter_effect {x : Site} (done : x.getter x.fn v args h = (.normal w,t)) :
    x.callback = .matching ∧ w = .undef ∧ Invoked x h v args t := by
  rw [Site.getter,ite_eq_left rfl] at done
  split at done
  next kind =>
    split at done
    next hit => cases done;exact ⟨kind,rfl,invoked hit⟩
    next => cases done
  next => cases done

theorem value_effect {x : Site} (done : x.call h fn v args = some (.normal w,t)) :
    ∃ i n, x.callback = .limit i n ∧ w = .primitive (.number n) ∧ fn = .object x.fn ∧
      Invoked x h v args t := by
  unfold Site.call at done
  split at done
  next i n kind =>
    split at done
    next same =>
      obtain ⟨u,run,endEq⟩ := Assign.bind_some_iff.mp done
      cases endEq
      exact ⟨i,n,kind,by rw [Site.result,kind],same,invoked run⟩
    next => cases done
  next => cases done

end JsProof.Test262.RegExpCompileSplit
