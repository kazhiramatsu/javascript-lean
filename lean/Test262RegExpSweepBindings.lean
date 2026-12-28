import Test262RegExpSweepInput

/-! The initial global projection is the pristine realm's global
object. All declared bindings are present before either assertion.
Order is significant at instantiation even with distinct names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.RegExpSweep
open Objects
open TopLevel (Env globalWrite varProperty)
open RegExpIterator (globalId)
open RegExpModifier (initial)
open Values (Text)

def start : Env := ⟨(initial.heap.node globalId).getD {},[]⟩

theorem global_object : initial.heap.node globalId = some start.target := rfl

def declare : List Key → Env → Option Env
  | [],e => some e
  | k::ks,e => (e.declare (.script false) k .variable).bind (declare ks)

inductive Declared : List Key → Env → Env → Prop
  | empty : Declared [] e e
  | next : (∀ strict, e.declare (.script strict) k .variable = some t) →
      Declared ks t z → Declared (k::ks) e z

theorem declared (ok : declare ks e = some z) : Declared ks e z := by
  induction ks generalizing e with
  | nil => cases ok;exact .empty
  | cons k ks ih =>
    rw [declare] at ok
    obtain ⟨t,action,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (fun _ => action) (ih rest)

def vacant (e : Env) (k : Key) :=
  decide (TopLevel.find k e.locals = none ∧ e.target.own k = some (varProperty .undef))

theorem vacant_bound (ok : vacant e k = true) : Bound e k .undef :=
  ⟨(of_decide_eq_true ok).1,(of_decide_eq_true ok).2⟩

def apart (m : Key) (x : Names) := m ≠ x.s ∧ m ≠ x.r ∧ m ≠ x.k

def keys (m : Key) (x : Names) (later : Bool) :=
  if later then [x.s,x.r,x.k,m] else [m,x.s,x.r,x.k]

def fresh (m : Key) (x : Names) (later : Bool) : Bool :=
  match declare (keys m x later) start with
  | none => false
  | some e =>
    decide (x.s ≠ x.r ∧ x.s ≠ x.k ∧ x.r ≠ x.k ∧ m ≠ x.s ∧ m ≠ x.r ∧ m ≠ x.k) &&
      vacant e x.s && vacant e x.r && vacant e x.k && vacant e m

structure Ready (x : Names) (e : Env) : Prop where
  separate : Separate x
  input : Bound e x.s .undef
  receiver : Bound e x.r .undef
  count : Bound e x.k .undef

theorem staged (ok : fresh m x later = true) :
    ∃ e, Declared (keys m x later) start e ∧ apart m x ∧ Ready x e ∧ Bound e m .undef := by
  unfold fresh at ok
  split at ok
  next => cases ok
  next e yes =>
    obtain ⟨abc,d⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨check,u⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨sr,sk,rk,side⟩ := of_decide_eq_true check
    exact ⟨e,declared yes,side,⟨⟨sr,sk,rk⟩,vacant_bound u,vacant_bound b,vacant_bound c⟩,vacant_bound d⟩

theorem Ready.keep (r : Ready x e) (ne : apart m x) (v : Objects.Value) :
    Ready x (globalWrite e m v) :=
  ⟨r.separate,r.input.keep (Ne.symm ne.1) _,r.receiver.keep (Ne.symm ne.2.1) _,
    r.count.keep (Ne.symm ne.2.2) _⟩

def initializeVars (x : Names) (e : Env) (s : Text) (i : Nat) : Env :=
  globalWrite (globalWrite (globalWrite e x.s (text s)) x.r (.object i)) x.k (num 0)

structure Initialized (x : Names) (e : Env) (s : Text) (i : Nat) : Prop where
  input : Written e x.s (text s) (globalWrite e x.s (text s))
  object : Written (globalWrite e x.s (text s)) x.r (.object i)
    (globalWrite (globalWrite e x.s (text s)) x.r (.object i))
  counter : Written (globalWrite (globalWrite e x.s (text s)) x.r (.object i)) x.k (num 0)
    (initializeVars x e s i)
  registers : Registers x s i 0 (initializeVars x e s i)

theorem Ready.initializeVars (ok : Ready x e) (s : Text) (i : Nat) : Initialized x e s i := by
  obtain ⟨sr,sk,rk⟩ := ok.separate
  obtain ⟨lhs,subject⟩ := ok.input.write (text s)
  obtain ⟨middle,ref⟩ := (ok.receiver.keep (Ne.symm sr) (text s)).write (.object i)
  obtain ⟨rhs,counter⟩ := ((ok.count.keep (Ne.symm sk) (text s)).keep
    (Ne.symm rk) (.object i)).write (num 0)
  exact ⟨lhs,middle,rhs,ok.separate,(subject.keep sr _).keep sk _,ref.keep rk _,counter⟩

end JsProof.Test262.RegExpSweep
