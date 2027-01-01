import FlowTlaKeyClock
import FlowLinearPair
import FlowClassComputedConstruct
import FlowClassComputedObserve
import Test262ModuleAwaitKeysRun

/-! The class and clock machines have disjoint stores. Lookup of the
receiver precedes suspension. Conversion of the key, invocation and
the assertion all occur after the identical numeric result returns. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)
open Values
open Classes
open Classes.WithComputed (State Stage Item Subject Assertion Receiver Access)
open Classes.ComputedFlow (Queue world)
open ModuleAwaitKeys (named Accessed Driver)
open Flow.Linear.Pair (left right left_then right_then left_iff right_iff)

abbrev Action := Flow.Linear.Pair.Combined Clock State ClassFlow.Dispatch ClassFlow.Reply
abbrev expansion : Flow.Expansion (Clock × State) ClassFlow.Dispatch ClassFlow.Reply :=
  Flow.Linear.Pair.expand ComputedFlow.expand
abbrev machine := Flow.plain expansion

variable {A B : Type} {s t : State} {c d : Clock} {b : B} {n : Nat}

def need (value : Option A) (k : A → Action B) : Action B :=
  match value with
  | some a => k a
  | none => .blocked "invalid key input"

theorem need_iff {v : Option A} {k : A → Action B} :
    Runs machine (need v k) (c,s) b (d,t) ↔
      ∃ a, v = some a ∧ Runs machine (k a) (c,s) b (d,t) := by
  cases v with
  | none => exact ⟨(fun h => by cases h),fun ⟨_,eq,_⟩ => by cases eq⟩
  | some a => exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => by cases eq; exact h⟩

def after (n : Nat) (op : ComputedFlow.ScriptStep B) : Action B :=
  (left (tick n)).bind fun _ => right op

theorem after_iff {op : ComputedFlow.ScriptStep B} :
    Runs machine (after n op) (c,s) b (d,t) ↔
      Awaited c n d ∧ Runs ComputedFlow.machine op s b t := by
  rw [after,left_then]
  constructor
  · rintro ⟨⟨⟩,mid,first,last⟩
    obtain ⟨step,rfl⟩ := right_iff.mp last
    exact ⟨tick_iff.mp first,step⟩
  · rintro ⟨step,last⟩
    exact ⟨(),d,tick_iff.mpr step,right_iff.mpr ⟨last,rfl⟩⟩

def install (q : Queue) (item : Item) : Action Queue :=
  need (ModuleAwaitKeys.itemAmount item) fun n => after n (ComputedFlow.element q item)

theorem install_iff {q y : Queue} {i : Item} :
    Runs machine (install q i) (c,s) y (d,t) ↔
      ∃ n, Awaited c n d ∧ named (q.stage s) i n (y.stage t) := by
  rw [install,need_iff]
  constructor
  · rintro ⟨n,num,steps⟩
    obtain ⟨tick,add⟩ := after_iff.mp steps
    exact ⟨n,tick,ModuleAwaitKeys.named_key num (ComputedFlow.element_iff.mp add)⟩
  · rintro ⟨n,tick,eq,_,_,_,add⟩
    exact ⟨n,by rw [ModuleAwaitKeys.itemAmount,eq]; rfl,
      after_iff.mpr ⟨tick,ComputedFlow.element_iff.mpr add⟩⟩

structure Site where
  base : Receiver
  str : Bool
  op : Access
  key : Nat

def site (a : Assertion) : Option Site := do
  let .none := a.before | none
  let .access receiver e str op := a.actual | none
  let n ← ModuleAwaitKeys.amount e
  return ⟨receiver,str,op,n⟩

theorem site_iff {a : Assertion} {loc : Site} :
    site a = some loc ↔ a.before = none ∧
      a.actual = .access loc.base (.atom (.literal (.natural loc.key))) loc.str loc.op := by
  constructor
  · unfold site
    cases eq : a.before with
    | some => intro h; cases h
    | none =>
      cases e : a.actual with
      | binding => intro h; cases h
      | access base x str op =>
        intro h
        obtain ⟨v,hit,h⟩ := Objects.Assign.bind_some_iff.mp h
        cases h
        exact ⟨rfl,by rw [ModuleAwaitKeys.literal_key hit]⟩
  · rintro ⟨none,actual⟩
    rw [site,none,actual]
    rfl

def access (a : Assertion) : Action Datum :=
  need (site a) fun loc =>
    .read fun w => need (loc.base.resolve w.2.heap) fun id =>
      after loc.key <| ComputedFlow.inspectAccess id (.atom (.literal (.natural loc.key))) loc.str loc.op

theorem access_iff {a : Assertion} {v : Datum} :
    Runs machine (access a) (c,s) v (d,t) ↔
      ∃ n, Awaited c n d ∧ Accessed s a n v t := by
  rw [access,need_iff]
  constructor
  · rintro ⟨loc,hit,run⟩
    obtain ⟨empty,eq⟩ := site_iff.mp hit
    rw [Runs.read_iff,need_iff] at run
    obtain ⟨id,base,steps⟩ := run
    obtain ⟨pause,done⟩ := after_iff.mp steps
    obtain ⟨x,k,same,key,ok⟩ := ComputedFlow.inspect_access.mp done
    change some (WithComputed.Prim.natural loc.key,s.global) = some (x,t.global) at same
    obtain ⟨rfl,globals⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨loc.key,pause,empty,globals.symm,loc.base,loc.str,loc.op,id,k,eq,base,key,
      (WithComputed.explicit_string _ _).symm.trans key,ok⟩
  · rintro ⟨n,pause,empty,global,base,str,op,id,key,actual,found,cast,_,done⟩
    refine ⟨⟨base,str,op,n⟩,site_iff.mpr ⟨empty,actual⟩,Flow.Runs.read_iff.mpr ?_⟩
    exact need_iff.mpr ⟨id,found,after_iff.mpr ⟨pause,ComputedFlow.inspect_access.mpr
      ⟨.natural n,key,by rw [global]; rfl,cast,done⟩⟩⟩

end JsProof.Test262.TlaKeyComposition
