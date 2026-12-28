import Test262RegExpNestCompare

/-! Fixed Script roles have distinct bindings. The loop cursor is
reused, including its repeated var declaration in the push loop.
The projection is valid under arbitrary stores to the ten roles. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open TopLevel (Env globalWrite)
open RegExpSweep (Bound Written Declared declare declared vacant vacant_bound start)

inductive Role where
  | subject | opening | closing | pattern | depth | cursor | rx | actual | expected | index
  deriving Lean.ToExpr, DecidableEq

def roles : List Role :=
  [.subject,.opening,.closing,.pattern,.depth,.cursor,.rx,.actual,.expected,.index]

structure Names where
  subject : String
  opening : String
  closing : String
  pattern : String
  depth : String
  cursor : String
  rx : String
  actual : String
  expected : String
  index : String
  deriving Lean.ToExpr

def Names.name (x : Names) : Role → String
  | .subject => x.subject
  | .opening => x.opening
  | .closing => x.closing
  | .pattern => x.pattern
  | .depth => x.depth
  | .cursor => x.cursor
  | .rx => x.rx
  | .actual => x.actual
  | .expected => x.expected
  | .index => x.index

def Names.key (x : Names) (r : Role) := PrimitiveHome.key (x.name r)

def Names.declarations (x : Names) := roles.map x.key

def Names.check (x : Names) :=
  roles.all fun a => Realm.scriptIdentifier (x.name a) && roles.all
    (fun b => decide (x.key a = x.key b → a = b))

def Names.ready (x : Names) :=
  x.check && match declare x.declarations start with
    | none => false
    | some e => roles.all fun r => vacant e (x.key r)

theorem every {f : Role → Bool} (ok : roles.all f = true) (r : Role) : f r = true := by
  unfold roles at ok
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true_iff,and_true] at ok
  cases r
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2.1
  · exact ok.2.2.2.1
  · exact ok.2.2.2.2.1
  · exact ok.2.2.2.2.2.1
  · exact ok.2.2.2.2.2.2.1
  · exact ok.2.2.2.2.2.2.2.1
  · exact ok.2.2.2.2.2.2.2.2.1
  · exact ok.2.2.2.2.2.2.2.2.2

def Separate (x : Names) :=
  (∀ a, Realm.scriptIdentifier (x.name a) = true) ∧
    ∀ a b, x.key a = x.key b → a = b

theorem separated {x : Names} (ok : x.check = true) : Separate x := by
  refine ⟨fun a => (Bool.and_eq_true_iff.mp (every ok a)).1,fun a b => ?_⟩
  exact of_decide_eq_true (every (Bool.and_eq_true_iff.mp (every ok a)).2 b)

abbrev State := Role → Objects.Value

def Ready (x : Names) (e : Env) (v : State) := ∀ a, Bound e (x.key a) (v a)

def update (v : State) (a : Role) (w : Objects.Value) : State :=
  fun b => if b = a then w else v b

theorem Ready.write (ok : Ready x e v) (different : Separate x) (a : Role) (w : Objects.Value) :
    Written e (x.key a) w (globalWrite e (x.key a) w) ∧
    Ready x (globalWrite e (x.key a) w) (update v a w) := by
  obtain ⟨step,slot⟩ := (ok a).write w
  refine ⟨step,?_⟩
  intro b
  rw [update]
  split
  next eq => subst b;exact slot
  next ne => exact (ok b).keep (fun same => ne (different.2 b a same)) w

abbrev History := List (Role × Objects.Value)

inductive Replay (x : Names) : Env → State → History → Prop
  | finish : Ready x e v → Replay x e v []
  | store : Ready x e v → Written e (x.key a) w t →
      Replay x t (update v a w) tail → Replay x e v ((a,w)::tail)

theorem replay (different : Separate x) (ok : Ready x e v) (writes : History) :
    Replay x e v writes := by
  induction writes generalizing e v with
  | nil => exact .finish ok
  | cons aw tail ih =>
    obtain ⟨a,w⟩ := aw
    obtain ⟨assigned,ready⟩ := ok.write different a w
    exact .store ok assigned (ih ready)

def Instantiated (x : Names) :=
  Separate x ∧ ∃ e, Declared x.declarations start e ∧
    ∀ writes : History, Replay x e (fun _ => .undef) writes

theorem instantiated {x : Names} (ok : x.ready = true) : Instantiated x := by
  obtain ⟨good,setup⟩ := Bool.and_eq_true_iff.mp ok
  have diff := separated good
  split at setup
  next => cases setup
  next e yes =>
    exact ⟨diff,e,declared yes,replay diff (fun r => vacant_bound (every setup r))⟩

end JsProof.Test262.RegExpNest
