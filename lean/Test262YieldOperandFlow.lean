import Test262YieldOperandRealm

/-!
Yield suspends after GetValue. An abrupt operand reaches catch
without an intervening suspension. A with environment survives while
suspended and is removed on resumption or an injected abrupt exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldOperand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)


inductive Body where
  | withScope (outer inner : Datum)
  | getter
  | absent
  deriving Repr, Lean.ToExpr

def Body.sloppy : Body → Bool
  | .withScope .. => true
  | _ => false

inductive Op where
  | localVar (v : V)
  | enter (v : V)
  | leave
  | reference
  | unresolved
  | caught (e : V)
  | emit (v : V)

def make (h : World) (v : V) (done : Bool) :=
  h.allocate (Reply.object ⟨v,done⟩)

def bind (h : World) (v : V) : World :=
  {h with extra:={h.extra with localValue:=v}}

def enter (h : World) (inner : V) :=
  let (i,t) := h.allocate (plain.put (key "x") (.fresh inner))
  {t with extra:={t.extra with withObject:=some i}}

def leave (h : World) : World := {h with extra:={h.extra with withObject:=none}}

def host (h : World) : Op → Option (V × World)
  | .localVar v => some (.undef,bind h v)
  | .enter v => if h.extra.strict || h.extra.withObject.isSome then none else some (.undef,enter h v)
  | .leave => if h.extra.withObject.isSome then some (.undef,leave h) else none
  | .reference => value h
  | .unresolved => missing h
  | .caught e => some (e,{h with extra:={h.extra with caught:=e}})
  | .emit v => let (i,t) := make h v false;some (.object i,t)

def yieldValue (v : V) : Flow Op :=
  .perform (.emit v) fun result => .yieldValue result

def lookup : Flow Op := .perform .reference yieldValue

def compile : Body → Flow Op
  | .withScope x y =>
    .perform (.localVar (.primitive x)) fun _ =>
      lookup.followedBy (.perform (.enter (.primitive y)) fun _ =>
        (lookup.protect none (.perform .leave fun _ => .stop .normal)).followedBy lookup)
  | .getter => yieldValue (.object spy)
  | .absent =>
    let read : Flow Op := .perform .unresolved fun e => .stop (.thrown e)
    read.protect (some fun e => .perform (.caught e) fun _ => .stop .normal) (.stop .normal)

abbrev State := GeneratorPause.State Op World

def initial (strict : Bool) (body : Body) : Option State := do
  guard (!(strict && body.sloppy))
  let h ← match body with
    | .getter => install (realm strict)
    | _ => some (realm strict)
  return ⟨.start (compile body),h⟩

def next (s : State) : Option (ObjectId × State) := do
  guard (decide (read s.store generatorId (key "next") = some (.object nextFn)))
  let (.normal id,t) ← GeneratorPause.invoke host make s .undef | none
  return (id,t)

def Stepped (s : State) (id : ObjectId) (t : State) :=
  read s.store generatorId (key "next") = some (.object nextFn) ∧
  Generator.Resumed (GeneratorPause.ops host make .undef generatorId)
    s () (.object generatorId) (.normal id,t)

theorem stepped {s i t} (ok : next s = some (i,t)) : Stepped s i t := by
  obtain ⟨_,check,rest⟩ := unpack ok
  obtain ⟨⟨r,u⟩,step,done⟩ := unpack rest
  cases r with
  | normal =>
    cases done
    exact ⟨of_decide_eq_true (guarded check),
      (GeneratorPause.resumed_iff _).mpr (GeneratorPause.observed_iff.mp step)⟩
  | _ => cases done

theorem inside (x y : V) :
    let h := enter (bind (realm false) x) y
    value h = some (y,h) ∧ value (leave h) = some (x,leave h) := ⟨rfl,rfl⟩

theorem before_pause (strict : Bool) :
    ∃ i t, next ⟨.start (compile .absent),realm strict⟩ = some (i,t) ∧
      t.phase = .closed ∧ t.store.extra.caught = .object (realm strict).nodes.length ∧
      read t.store i (key "done") = some (flag true) :=
  ⟨_,_,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.YieldOperand
