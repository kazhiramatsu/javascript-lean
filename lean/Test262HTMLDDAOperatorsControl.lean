import Test262HTMLDDAOperatorsExpr

/-! Conditional assignments use the original reference, only after
the selected right-hand side completes. A short circuit produces the
unconverted left value and preserves the complete environment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAOperators
open Objects TopLevel
open GeneratorMeta (V key flag guarded)
open HTMLDDA (Gate demand)

inductive Lhs where
  | value (a : Operand)
  | reference (name : String)
  deriving Repr, Lean.ToExpr

def Lhs.input : Lhs → Operand
  | .value a => a
  | .reference x => ⟨.plain,.name x⟩

def Lhs.commit (l : Lhs) (g : Env) (v : V) : Option Env :=
  match l with
  | .value _ => some g
  | .reference x => g.assign (.script false) (key x) v

inductive Committed (g : Env) (v : V) : Lhs → Env → Prop where
  | unchanged : Committed g v (.value a) g
  | assigned : (∀ strict, g.assign (.script strict) (key x) v = some t) →
      Committed g v (.reference x) t

theorem committed {l g v t} (ok : Lhs.commit l g v = some t) : Committed g v l t := by
  cases l with
  | value a => cases ok; exact .unchanged
  | reference x =>
    apply Committed.assigned
    intro strict
    rw [(modes g (key x) v strict).2.2]
    exact ok

inductive Expression where
  | plain (p : Pure)
  | lazy (op : Gate) (left : Lhs) (rhs : Atom)
  deriving Repr, Lean.ToExpr

def evaluate (g : Env) : Expression → Option (V × Env)
  | .plain p => do return (← pureValue g p,g)
  | .lazy op l a => do
    let x ← load g l.input
    if demand slot x op then
      let v ← read g a
      return (v,← l.commit g v)
    else return (x,g)

inductive Evaluated (g : Env) : Expression → V → Env → Prop where
  | plain : PureValue g p v → Evaluated g (.plain p) v g
  | skip : Loaded g l.input x → demand slot x op = false → Evaluated g (.lazy op l a) x g
  | right : Loaded g l.input x → demand slot x op = true → Read g a v →
      Committed g v l t → Evaluated g (.lazy op l a) v t

theorem evaluated {g e v t} (ok : evaluate g e = some (v,t)) : Evaluated g e v t := by
  cases e <;> unfold evaluate at ok
  · obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .plain (computed hit)
  · obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes =>
      obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,put,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .right (loaded left) yes (resolved right) (committed put)
    next no =>
      cases rest
      exact .skip (loaded left) (Bool.eq_false_iff.mpr no)

theorem short_circuit {g} {l : Lhs} {x op} (hit : load g l.input = some x)
    (skip : demand slot x op = false) (rhs : Atom) :
    evaluate g (.lazy op l rhs) = some (x,g) := by
  rw [evaluate,hit]
  dsimp only [Bind.bind,Option.bind]
  rw [skip]
  rfl

theorem require_rhs {g} {l : Lhs} {x op a} (hit : load g l.input = some x)
    (need : demand slot x op = true) (missing : read g a = none) :
    evaluate g (.lazy op l a) = none := by
  rw [evaluate,hit]
  dsimp only [Bind.bind,Option.bind]
  rw [need,missing]
  rfl

inductive Command where
  | assertion (e : Expression) (expected : Atom)
  | throwIf (test : Atom) (name : String) (rhs : Atom)
  deriving Repr, Lean.ToExpr

def execute (g : Env) : Command → Option Env
  | .assertion e a => do
    let (v,t) ← evaluate g e
    let w ← read t a
    guard (Identity.same v w)
    return t
  | .throwIf a x b => do
    let v ← read g a
    guard (!HTMLDDA.truth slot v)
    let w ← read g b
    g.assign (.script false) (key x) w

inductive Executed (g : Env) : Command → Env → Prop where
  | assertion : Evaluated g e v t → Read t a v → Executed g (.assertion e a) t
  | elseBranch : Read g a v → HTMLDDA.truth slot v = false → Read g b w →
      (∀ strict, g.assign (.script strict) (key x) w = some t) → Executed g (.throwIf a x b) t

theorem executed {g c t} (ok : execute g c = some t) : Executed g c t := by
  cases c <;> unfold execute at ok
  · obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,rhs,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    cases (Identity.same_iff _ _).mp (guarded same)
    exact .assertion (evaluated ran) (resolved rhs)
  · obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,no,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,rhs,put⟩ := Assign.bind_some_iff.mp rest
    have h := guarded no
    rw [Bool.not_eq_true'] at h
    refine .elseBranch (resolved test) h (resolved rhs) ?_
    intro strict
    rw [(modes g _ w strict).2.2]
    exact put

end JsProof.Test262.HTMLDDAOperators
