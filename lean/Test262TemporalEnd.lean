import Test262TemporalEndBody

/-!
Instantiate the three lexical bindings and count from one to the
exclusive limit. The counter is a Script var, still readable after
the last failed comparison. Each step preserves previous heap nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalEnd
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)
open TemporalDay (Trial Extension Step)
open CountedLoop (value)

open CountedLoop (Runs Declared Finished)

def initialEnv (o : Object) (p : Program) (opt : ObjectId) : Env :=
  let a := (Env.mk o []).push (key "calendar") TopLevel.Kind.constant.initial
  let b := a.push (key "options") TopLevel.Kind.constant.initial
  let c := b.push (key "year") TopLevel.Kind.constant.initial
  let d := c.push (key "calendar") ⟨some (str p.params.system.name),false⟩
  let e := d.push (key "options") ⟨some (.object opt),false⟩
  e.push (key "year") ⟨some (value p.year),false⟩

def Fixed (strict : Bool) (p : Program) (opt : ObjectId) (env : Env) :=
  let g := Goal.script strict
  env.read g (key "calendar") = some (str p.params.system.name) ∧
    env.read g (key "options") = some (.object opt) ∧
    env.read g (key "year") = some (value p.year) ∧
    ∀ x, env.assign g (key "calendar") x = none ∧ env.assign g (key "options") x = none ∧
      env.assign g (key "year") x = none

theorem fixed (o : Object) (strict : Bool) (p : Program) (opt : ObjectId) :
    let g := Goal.script strict
    let env := initialEnv o p opt
    (∃ a b c d e : Env, (Env.mk o []).declare g (key "calendar") .constant = some a ∧
      a.declare g (key "options") .constant = some b ∧ b.declare g (key "year") .constant = some c ∧
      c.initialize (key "calendar") (str p.params.system.name) = some d ∧
      d.initialize (key "options") (.object opt) = some e ∧ e.initialize (key "year") (value p.year) = some env) ∧
    Fixed strict p opt env ∧ TopLevel.find (key "month") env.locals = none := by
  exact ⟨⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,rfl⟩

def Completed (strict : Bool) (r : Realm) (p : Program) (w : World S) (o : Object) (store : Calendars) :=
  let opt := w.heap.nodes.length
  let env := initialEnv o p opt
  let a := w.push (TemporalMerge.options r.base) none
  let start : Cursor S := ⟨a,store⟩
  Fixed strict p opt env ∧ OptionAt r.base a opt ∧
    ∃ firstEnv final t,
      Declared env (key "month") strict 1 firstEnv ∧
      Runs strict (key "month") p.limit (Body strict r p opt) 1 firstEnv start final t ∧
      Finished env (key "month") strict p.limit final ∧
      Fixed strict p opt final ∧ Invariant r p opt start t ∧ Extension w store t.world t.store

theorem getters {k : CalendarYear.Kind} (date : k ≠ .yearMonth) :
    "daysInMonth" ∈ TemporalAPI.getters k.family.name ∧ "day" ∈ TemporalAPI.getters k.family.name := by
  cases k with
  | yearMonth => contradiction
  | _ => exact ⟨TemporalGetter.member rfl,TemporalGetter.member rfl⟩

structure Verified (strict : Bool) (p : Program) : Prop where
  factory : p.params.factory.Listed
  method : p.params.site.target.Listed
  count : "daysInMonth" ∈ TemporalAPI.getters p.params.kind.family.name
  day : "day" ∈ TemporalAPI.getters p.params.kind.family.name
  possible : Valid Example.realm p.params (Example.world p.params)
  execute : ∀ (S : Type) (r : Realm) (w : World S) (o : Object) (store : Calendars),
    Valid r p.params w → o.own (key "month") = none → o.extensible = true →
      Completed strict r p w o store

theorem verified {p : Program} (ok : check p) (strict : Bool) : Verified strict p := by
  obtain ⟨bounds,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨family,lo,hi⟩ := of_decide_eq_true bounds
  obtain ⟨count,day⟩ := getters family
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known p.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known p.params.kind).2,count,day,Example.valid _,?_⟩
  intro S r w o store live fresh ext
  let opt := w.heap.nodes.length
  let env := initialEnv o p opt
  let a := w.push (TemporalMerge.options r.base) none
  let start : Cursor S := ⟨a,store⟩
  obtain ⟨_,node,slot,keep⟩ := w.push_state (TemporalMerge.options r.base) none
  obtain ⟨_,constants,missing⟩ := fixed o strict p opt
  have rule := closed strict r p opt start
  have ready : Invariant r p opt start start :=
    ⟨live.keep keep,⟨node,slot⟩,TemporalDay.same a.unchanged _⟩
  obtain ⟨before,after,t,assign,trace,finish,post⟩ :=
    CountedLoop.counted (env := env) rule strict checks (Nat.le_of_lt lo)
      (Nat.le_trans hi (by decide : 14 ≤ 2^53)) missing fresh ext ready
  refine ⟨constants,⟨node,slot⟩,before,after,t,assign,trace,finish,?_,post,
    (TemporalDay.same keep _).trans post.extend⟩
  change Fixed strict p opt (Env.mk after.target after.locals)
  rw [finish.kept.1]
  exact (fixed after.target strict p opt).2.1

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalEnd
