import Test262AsyncPromiseOrderAccept

/-!
Effects of eager argument evaluation. The group and listener tables
only grow during the synchronous launch, while the executed job list
is untouched. Native claims, subscription and enqueueing each retain
the effect relation of the shared promise engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (World Segment)
open Async (bind_some)

structure Setup (s t : State) : Prop where
  native : Segment s.world t.world
  same : t.entries = s.entries
  listeners : ∃ added, t.listeners = added ++ s.listeners
  groups : ∃ added, t.groups = added ++ s.groups

variable {s t u : State} {v : Async.Value} {g : Group}

theorem Setup.refl (s : State) : Setup s s :=
  ⟨.refl _,rfl,⟨[],rfl⟩,⟨[],rfl⟩⟩

theorem Setup.replace {w : World} (ok : Segment s.world w) : Setup s (s.replace w) :=
  ⟨ok,rfl,⟨[],rfl⟩,⟨[],rfl⟩⟩

theorem Setup.trans (a : Setup s t) (b : Setup t u) : Setup s u := by
  obtain ⟨x,cx⟩ := a.listeners
  obtain ⟨y,cy⟩ := b.listeners
  obtain ⟨i,gi⟩ := a.groups
  obtain ⟨j,gj⟩ := b.groups
  exact ⟨a.native.trans b.native,b.same.trans a.same,
    ⟨y ++ x,by rw [cy,cx,List.append_assoc]⟩,⟨j ++ i,by rw [gj,gi,List.append_assoc]⟩⟩

theorem Setup.listen {id : Nat} {route : Route} (ok : s.listen id route = some t) :
    Setup s t := by
  unfold State.listen at ok
  obtain ⟨_,sent,ok⟩ := bind_some ok
  cases ok
  exact ⟨(Segment.allocate s.world).trans (Segment.listen sent),rfl,
    ⟨[⟨s.listeners.length,id,s.world.fresh,route⟩],rfl⟩,⟨[],rfl⟩⟩

theorem Setup.chain {links : List Link} {r : Async.Value}
    (ok : chain s v links = some (r,t)) : Setup s t := by
  induction links generalizing s v with
  | nil => cases ok; exact refl _
  | cons p ps ih =>
    cases v with
    | promise _ =>
      rw [AsyncPromiseOrder.chain] at ok
      obtain ⟨_,sent,ok⟩ := bind_some ok
      exact (listen sent).trans (ih ok)
    | _ => cases ok

theorem Setup.reserve (s : State) (g : Group) : Setup s (s.reserve g) :=
  ⟨(Segment.allocate s.world).trans (Segment.object _),rfl,⟨[],rfl⟩,⟨[g],rfl⟩⟩

theorem Setup.enroll {i : Nat} (ok : s.enroll g i v = some t) : Setup s t := by
  unfold State.enroll at ok
  obtain ⟨⟨_,_⟩,input,ok⟩ := bind_some ok
  exact (replace (Segment.immediate input)).trans (listen ok)

theorem Setup.register {i : Nat} {xs : List Async.Value}
    (ok : register s g i xs = some t) : Setup s t := by
  induction xs generalizing s i with
  | nil => cases ok; exact refl _
  | cons x xs ih =>
    rw [AsyncPromiseOrder.register] at ok
    obtain ⟨_,one,ok⟩ := bind_some ok
    exact (enroll one).trans (ih ok)

theorem close_effect {r : Option Async.Outcome} {a b : World}
    (ok : complete g a r = some b) : Segment a b := by
  cases r with
  | none => cases ok; exact .refl _
  | some _ => exact .attempt ok

theorem Setup.collect {op : AsyncPromiseIter.Op} {xs : List Async.Value}
    (ok : collect s op xs = some (v,t)) : Setup s t := by
  unfold AsyncPromiseOrder.collect at ok
  obtain ⟨_,ordered,ok⟩ := bind_some ok
  obtain ⟨_,result,ok⟩ := bind_some ok
  cases ok
  exact ((reserve s _).trans (register ordered)).trans (replace (close_effect result))

def Safe (eval : Eval α) : Prop :=
  ∀ {s t x v}, eval s x = some (v,t) → Setup s t

theorem safe_leaf : Safe leaf := by
  intro s t x v ok
  cases x with
  | literal _ => cases ok; exact .refl _
  | head h =>
    rw [leaf] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := bind_some ok
    cases ok
    exact .replace (Segment.start ran)

theorem ValuesOf.setup {eval : Eval α} {xs : List α} {vs : List Async.Value}
    (ok : ValuesOf eval s xs vs t) (safe : Safe eval) : Setup s t := by
  induction ok with
  | nil => exact .refl _
  | next one _ ih => exact (safe one).trans ih

theorem safe_begin {eval : Eval α} (safe : Safe eval) : Safe (begin eval) := by
  intro s t x v ok
  cases x with
  | simple _ => exact safe_leaf ok
  | collect _ _ =>
    obtain ⟨_,_,inputs,group⟩ := collection_iff.mp ok
    exact (inputs.setup safe).trans (Setup.collect group)

theorem safe_eval {eval : Eval α} (safe : Safe eval) : Safe (evaluate eval) := by
  intro s t x v ok
  unfold evaluate at ok
  obtain ⟨⟨_,_⟩,entered,ok⟩ := bind_some ok
  exact (safe_begin safe entered).trans (Setup.chain ok)

theorem Setup.push {n : Nat} (ok : s.push n = some t) : Setup s t := by
  unfold State.push at ok
  obtain ⟨_,step,ok⟩ := bind_some ok
  cases ok
  exact replace (Segment.append step)

theorem Setup.init {first : Option Nat} (ok : s.init first = some t) : Setup s t := by
  unfold State.init at ok
  obtain ⟨_,ok⟩ := AsyncPromiseIter.guardSome ok
  have initial : Setup s (s.replace {s.world with array := true}) := replace (.refl _)
  cases first with
  | none => cases ok; exact initial
  | some _ => exact initial.trans (push ok)

theorem Setup.store {name : Option String} (ok : store s v name = some t) : Setup s t := by
  unfold AsyncPromiseOrder.store at ok
  cases v with
  | promise _ =>
    cases name with
    | none => cases ok; exact refl _
    | some _ =>
      obtain ⟨_,ok⟩ := AsyncPromiseIter.guardSome ok
      cases ok
      exact replace (.refl _)
  | _ => cases ok

theorem Setup.execute {st : Statement} (ok : execute s st = some t) : Setup s t := by
  cases st with
  | init => exact init ok
  | push => exact push ok
  | eval =>
    rw [AsyncPromiseOrder.execute] at ok
    obtain ⟨⟨_,_⟩,arg,ok⟩ := bind_some ok
    exact (safe_eval (safe_eval safe_leaf) arg).trans (store ok)

theorem Setup.launch {stmts : List Statement} (ok : launch s stmts = some t) : Setup s t := by
  induction stmts generalizing s with
  | nil => cases ok; exact refl _
  | cons op ops ih =>
    rw [AsyncPromiseOrder.launch] at ok
    obtain ⟨_,step,ok⟩ := bind_some ok
    exact (execute step).trans (ih ok)

end JsProof.Test262.AsyncPromiseOrder
