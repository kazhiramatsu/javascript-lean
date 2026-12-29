import Test262YieldLiteralRealm
import Test262GeneratorPause

/-!
The continuation holds the pending assignment and the remainder of
the template. The first resume leaves the binding untouched. A return
or throw injected at the yield bypasses both normal-path writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open StringScripts (World)
open JsProof.Test262.RegExpContext (invoke project Invoked invoked)

def Form.output (v : V) : Form → Option V
  | .regexp .. => some v
  | .template t n => t.interpolate n v

def Form.input (m : Memory) : Form → V
  | .regexp .. => m.sent
  | .template _ n => num n

inductive Op where
  | emit (form : Form)
  | assign (form : Form) (input : V)
  | finish (value : Bool)

def emit (m : Memory) (form : Form) :=
  let (v,t) := operand m form
  make t v false

def host (m : Memory) : Op → Option (V × Memory)
  | .emit form =>
    let pair := emit m form
    some (.object pair.1,pair.2)
  | .assign form x => do
    let value ← form.output x
    return (value,{m with assigned:=value})
  | .finish b => some (flag b,{m with complete:=b})

def resume (p : Plan) (q : YieldDelegate.Request) : Flow Op :=
  match q.method with
  | .next => .perform (.assign p.form q.value) fun _ =>
    .perform (.finish p.final) fun _ => .stop .normal
  | _ => .stop (GeneratorControl.injected q)

def compile (p : Plan) : Flow Op :=
  .perform (.emit p.form) fun result => .pause result (resume p)

abbrev State := GeneratorPause.State Op Memory

def initial (p : Plan) : State := ⟨.start (compile p),start p⟩

def next (s : State) (input : V) : Option (ObjectId × State) := do
  guard (decide (read s.store s.store.iterator (key "next") = some (.object s.store.nextFn)))
  let (.normal id,t) ← GeneratorPause.invoke host make s input | none
  return (id,t)

def Stepped (s : State) (x : V) (id : ObjectId) (t : State) :=
  let m := s.store
  Get StringScripts.getter m.realm.heap m.iterator (key "next") (.object m.iterator)
    3 (.normal (.object m.nextFn),m.realm.heap) ∧
  Generator.Resumed (GeneratorPause.ops host make x m.iterator)
    s () (.object m.iterator) (.normal id,t)

theorem stepped {s x i t} (ok : next s x = some (i,t)) : Stepped s x i t := by
  obtain ⟨_,check,rest⟩ := unpack ok
  obtain ⟨⟨r,u⟩,step,done⟩ := unpack rest
  cases r with
  | normal =>
    cases done
    exact ⟨got (of_decide_eq_true (guarded check)),
      (GeneratorPause.resumed_iff _).mpr (GeneratorPause.observed_iff.mp step)⟩
  | _ => cases done

theorem suspended (m : Memory) (p : Plan) (x : V) :
    let r := emit m p.form
    GeneratorPause.invoke host make ⟨.start (compile p),m⟩ x =
      some (.normal r.1,⟨.paused (resume p),r.2⟩) ∧
      r.2.assigned = m.assigned ∧ r.2.complete = m.complete ∧ r.2.sent = m.sent := by
  refine ⟨rfl,?_⟩
  cases p.form <;> exact ⟨rfl,rfl,rfl⟩

theorem assigned {p : Plan} {x v} (h : p.form.output x = some v) (m : Memory) :
    let u := {m with assigned:=v,complete:=p.final}
    GeneratorPause.invoke host make ⟨.paused (resume p),m⟩ x =
      some (GeneratorPause.complete make u .undef) := by
  have put : host m (.assign p.form x) = some (v,{m with assigned:=v}) := by
    rw [host,h];rfl
  dsimp only [GeneratorPause.invoke,GeneratorPause.Stage.continueWith,resume]
  rw [GeneratorControl.drive,put]
  rfl

theorem bypass (p : Plan) (v : V) :
    resume p ⟨.raise,v⟩ = .stop (.thrown v) ∧
    resume p ⟨.leave,v⟩ = .stop (.returned v) := ⟨rfl,rfl⟩

theorem identity (m : Memory) (r s b c x) :
    let p : Plan := ⟨.regexp r s,b,c⟩
    GeneratorPause.invoke host make ⟨.paused (resume p),m⟩ x =
      some (GeneratorPause.complete make {m with assigned:=x,complete:=c} .undef) :=
  assigned (p:=⟨.regexp r s,b,c⟩) (x:=x) rfl m

end JsProof.Test262.YieldLiteral
