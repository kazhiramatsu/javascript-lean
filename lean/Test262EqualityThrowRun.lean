import Test262EqualityThrowCall

/-!
The catch environment binds the thrown value locally. Ordered strict comparisons are read-only and use precisely that binding. The outer failed mismatch test enters the else branch, where the second check must also succeed. On return the catch binding is discarded and all preceding call effects remain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityThrow
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open BinaryScript (World evaluate initial)
open AnnexProperty (allowed permit)

inductive Input where
  | localE
  | literal (v : V)
  deriving Lean.ToExpr

def Input.read (v : V) : Input → V
  | .localE => v
  | .literal x => x

structure Guard where
  left : Input
  negative : Bool
  right : Input
  expected : Bool
  deriving Lean.ToExpr

def Guard.holds (e : V) (q : Guard) : Bool :=
  decide ((ObjectBox.strict (q.left.read e) (q.right.read e) != q.negative) = q.expected)

def Guard.Evaluated (e : V) (q : Guard) :=
  ∀ h, BinaryScript.applyValues (.equal true q.negative) (q.left.read e) (q.right.read e) h =
    some (.ok (flag q.expected),h)

theorem guard_iff : Guard.holds e q = true ↔ Guard.Evaluated e q := by
  rw [Guard.holds,decide_eq_true_eq]
  constructor
  · intro hit h
    change some (Except.ok (flag (ObjectBox.strict (q.left.read e) (q.right.read e) !=
      q.negative)),h) = some ((Except.ok (ε:=BinaryScript.Fault) (flag q.expected)),h)
    rw [hit]
  · intro step
    have ok := step initial
    change some ((Except.ok (ε:=BinaryScript.Fault) (flag (ObjectBox.strict
      (q.left.read e) (q.right.read e) != q.negative))),initial) =
      some (.ok (flag q.expected),initial) at ok
    exact (Values.Datum.flag.inj (Objects.Value.primitive.inj
      (Except.ok.inj (Prod.mk.inj (Option.some.inj ok)).1)))

structure Block where
  source : Source
  first : Guard
  next : Option Guard
  deriving Lean.ToExpr

def Block.passes (b : Block) (e : V) :=
  b.first.holds e && b.next.all (Guard.holds e)

def handler (b : Block) : TryFlow.Handler World V := fun e h => do
  guard (b.passes e)
  pure (.normal (some .undef),h)

def Completes (mode : Bool) (h : World) (b : Block) (t : World) :=
  TryFlow.Execution .undef (action mode b.source) (some (handler b)) none h
    (.normal (some .undef),t)

theorem caught {e : V} (raised : action mode b.source h = some (.thrown e,w)) :
    Completes mode h b t ↔ b.passes e = true ∧ t = w := by
  rw [Completes,TryFlow.caught_iff raised]
  constructor
  · rintro ⟨r,hit,finish⟩
    obtain ⟨_,checked,last⟩ := unpack hit
    cases last; cases finish
    exact ⟨allowed checked,rfl⟩
  · rintro ⟨checked,rfl⟩
    exact ⟨_,repack (permit checked) rfl,rfl⟩

theorem both_guards (b : Block) (more : b.next = some inner) (ok : b.passes v = true) :
    Guard.Evaluated v b.first ∧ Guard.Evaluated v inner := by
  rw [Block.passes,more,Bool.and_eq_true] at ok
  exact ⟨guard_iff.mp ok.1,guard_iff.mp ok.2⟩

theorem caught_left (ok : Completes mode (setup x y) ⟨.calls neg,g,some k⟩ t) :
    Guard.Evaluated x g ∧ Guard.Evaluated x k ∧
    t = BinaryScript.record (setup x y) first .undef [] ∧
    t.extra.calls = [⟨first,.undef,[]⟩] ∧ BinaryScript.lookup t "e" = none := by
  obtain ⟨pass,rfl⟩ := (caught (pair_threw mode neg x y)).mp ok
  have pair := both_guards _ rfl pass
  exact ⟨pair.1,pair.2,rfl,rfl,rfl⟩

def tried (mode : Bool) (h : World) (b : Block) : Option World := do
  let (.normal (some (.primitive .undef)),t) ←
    TryFlow.run .undef (action mode b.source) (some (handler b)) none h | none
  pure t

theorem tried_iff : tried mode h b = some t ↔ Completes mode h b t := by
  constructor
  · intro ok
    obtain ⟨_,hit,last⟩ := unpack ok
    split at last
    next => cases last; exact TryFlow.run_iff.mp hit
    next => cases last
  · intro steps; exact repack (TryFlow.run_iff.mpr steps) rfl

def drive (mode : Bool) (h : World) : List Block → Option World
  | [] => some h
  | block::xs => do drive mode (← tried mode h block) xs

inductive Blocks (mode : Bool) : World → List Block → World → Prop
  | nil : Blocks mode h [] h
  | cons : Completes mode h b t → Blocks mode t xs u → Blocks mode h (b::xs) u

theorem drive_iff : drive mode h xs = some t ↔ Blocks mode h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok; exact .nil
    | cons b xs ih =>
      obtain ⟨_,first,more⟩ := unpack ok
      exact .cons (tried_iff.mp first) (ih more)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack (tried_iff.mpr first) ih

inductive Program where
  | calls (x y : V) (negative : Bool) (outer inner : Guard)
  | literals (xs : List (V × Guard))
  deriving Lean.ToExpr

def literal (pair : V × Guard) : Block := ⟨.literal pair.1,pair.2,none⟩

def run (mode : Bool) : Program → Option World
  | .calls x y neg g k => tried mode (setup x y) ⟨.calls neg,g,some k⟩
  | .literals xs => drive mode initial (xs.map literal)

def Runs (mode : Bool) : Program → World → Prop
  | .calls x y neg g k,t => Completes mode (setup x y) ⟨.calls neg,g,some k⟩ t
  | .literals xs,t => Blocks mode initial (xs.map literal) t

theorem run_iff : run mode p = some t ↔ Runs mode p t := by
  cases p with
  | calls => exact tried_iff
  | literals => exact drive_iff

theorem literals_restore {xs : List (V × Guard)} (ok : Blocks mode h (xs.map literal) t) : t = h := by
  induction xs generalizing h with
  | nil => cases ok; rfl
  | cons head tail ih =>
    cases ok with
    | cons done more =>
      obtain ⟨_,rfl⟩ := (caught (b := literal head) (mode:=mode) (h:=h)
        (e:=head.1) (w:=h) rfl).mp done
      exact ih more

end JsProof.Test262.EqualityThrow
