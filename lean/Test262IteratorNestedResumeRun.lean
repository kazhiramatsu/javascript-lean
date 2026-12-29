import Test262IteratorNestedResumeCalls

/-! Each iteration selects a method, reads its inherited call property,
and allocates a suspended helper. Observations are made on the heap
following the request. The uncaught path also demands evidence that
the callback attempted the nested call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorNestedResume
open Objects
open GeneratorMeta (guarded)
open IteratorTrace (Memory)
open IteratorConsumer (beginHelper Began began resume Resumed resumed)
open IteratorRealmResult (items)
open IteratorFrom (ObjectResult)
open IteratorLive (Expected expect)

inductive Request where
  | throws
  | result (goal : ObjectResult) (bitValue : Option Bool)
  deriving Repr, Lean.ToExpr

def status (h : Memory) : Option Bool → Bool
  | none => true
  | some b => decide (flag h = some (IteratorClosure.on b))

def observe : Request → IteratorTrace.Response → Bool
  | .throws, (.typeError,t) => status t (some true)
  | .throws, _ => false
  | .result goal b,out => status out.2 b && expect (.fields goal) out

inductive Observed : Request → IteratorTrace.Response → Prop where
  | escaped : flag t = some (IteratorClosure.on true) → Observed .throws (.typeError,t)
  | returned : status out.2 b = true → Expected (.fields goal) out → Observed (.result goal b) out

theorem observed {c out} (ok : observe c out = true) : Observed c out := by
  cases c with
  | throws =>
    obtain ⟨tag,t⟩ := out
    cases tag with
    | typeError => exact .escaped (of_decide_eq_true ok)
    | _ => cases ok
  | result =>
    obtain ⟨marked,seen⟩ := Bool.and_eq_true_iff.mp ok
    exact .returned marked (IteratorLive.expected seen)

def run (r : Row) (n : Option Nat) (id : ObjectId) (h : Memory) : List Request → Option Memory
  | [] => some h
  | c :: cs => do
    let out ← resume (hooks r n id) h id .next []
    guard (observe c out)
    run r n id out.2 cs

inductive Steps (r : Row) (n : Option Nat) (id : ObjectId) :
    Memory → List Request → Memory → Prop where
  | done : Steps r n id h [] h
  | more : Resumed (hooks r n id) h id .next out → Observed c out →
      Steps r n id out.2 cs u → Steps r n id h (c::cs) u

theorem steps {r n id h cs u} (ok : run r n id h cs = some u) : Steps r n id h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp rest
    exact .more (resumed ran) (observed (guarded test)) (ih rest)

structure Plan where
  input : List Nat
  trigger : Option Nat
  requests : List Request
  deriving Repr, Lean.ToExpr

def trial (p : Plan) (h : Memory) (r : Row) : Option Memory := do
  let (i,t) ← IteratorRealms.values h (items p.input)
  guard (selector t r)
  guard (IteratorInputs.intrinsicAt t i r.entry.method)
  guard (callable t r.entry.method)
  let (j,u) ← beginHelper IteratorInputs.context r.entry.method
    (mark t false) i (.object IteratorInputs.callback)
  run r p.trigger j u p.requests

def Trial (p : Plan) (h : Memory) (r : Row) (v : Memory) :=
  ∃ i t j u, IteratorRealms.Source h (items p.input) i t ∧ selector t r = true ∧
    IteratorInputs.Lookup t i r.entry.method ∧ callable t r.entry.method = true ∧
    Began IteratorInputs.context r.entry.method (mark t false) i
      (.object IteratorInputs.callback) j u ∧ Steps r p.trigger j u p.requests v

theorem trial_ok {p h r v} (ok : trial p h r = some v) : Trial p h r v := by
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,choice,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,invoke,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,u⟩,open_,tail⟩ := Assign.bind_some_iff.mp rest
  exact ⟨i,t,j,u,IteratorRealms.source made,guarded choice,IteratorInputs.lookup_ok (guarded lookup),
    guarded invoke,began open_,steps tail⟩

def loop (p : Plan) (h : Memory) : List Row → Option Memory
  | [] => some h
  | r :: rs => do
    let t ← trial p h r
    loop p t rs

inductive Loop (p : Plan) : Memory → List Row → Memory → Prop where
  | done : Loop p h [] h
  | more : Trial p h r t → Loop p t rs u → Loop p h (r::rs) u

theorem looped {p h rs u} (ok : loop p h rs = some u) : Loop p h rs u := by
  induction rs generalizing h with
  | nil => cases ok; exact .done
  | cons r rs ih =>
    rw [loop] at ok
    obtain ⟨_,ran,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (trial_ok ran) (ih tail)

inductive Program where
  | extracted (xs : List Nat)
  | table (es : List Entry) (p : Plan)
  deriving Repr, Lean.ToExpr

def execute (es : List Entry) (p : Plan) : Option Memory := do
  let (rs,t) ← start es
  loop p t rs

def check : Program → Bool
  | .extracted xs => (unbound xs).isSome
  | .table es p => (execute es p).isSome

def Verified : Program → Prop
  | .extracted xs => ∃ id t, IteratorCrossBrand.Mapped IteratorCrossBrand.initial xs id t ∧
      Read t id ∧ unbound xs = some (.typeError,t) ∧
      ∀ src kind, IteratorObjects.validate src kind .undef = .typeError
  | .table es p => ∃ rs t u, Started es rs t ∧ Loop p t rs u

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | extracted xs =>
    cases hit : unbound xs with
    | none => rw [check,hit] at ok; cases ok
    | some out =>
      obtain ⟨id,t,begin,read,rfl,noReceiver⟩ := before_callback hit
      exact ⟨id,t,begin,read,hit,noReceiver⟩
  | table es p =>
    cases hit : execute es p with
    | none => rw [check,hit] at ok; cases ok
    | some u =>
      unfold execute at hit
      obtain ⟨⟨rs,t⟩,built,ran⟩ := Assign.bind_some_iff.mp hit
      exact ⟨rs,t,u,started built,looped ran⟩

end JsProof.Test262.IteratorNestedResume
