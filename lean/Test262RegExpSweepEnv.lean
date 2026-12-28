import Test262RegExpSweepExec
import ObjectGlobalBindingRules

/-! Project the fresh Script var properties separately from the
intrinsic realm. No callback, direct eval or computed global access
can observe this split. Both Script goals use the same writable cells. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Text Number)
open TopLevel (Env varProperty globalWrite)
open PrimitiveHome (key)

def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))
def text (s : Text) := Objects.Value.primitive (.text s)

structure Bound (e : Env) (k : Key) (v : Objects.Value) : Prop where
  unshadowed : TopLevel.find k e.locals = none
  data : e.target.own k = some (varProperty v)

def Read (e : Env) (k : Key) (v : Objects.Value) :=
  ∀ strict, e.read (.script strict) k = some v

def Written (e : Env) (k : Key) (v : Objects.Value) (t : Env) :=
  ∀ strict, e.assign (.script strict) k v = some t

theorem Bound.read (ok : Bound e k v) : Read e k v := by
  intro strict
  simp only [Env.read,ok.unshadowed,ok.data,varProperty]

theorem Bound.write (ok : Bound e k v) (w : Objects.Value) :
    Written e k w (globalWrite e k w) ∧ Bound (globalWrite e k w) k w := by
  refine ⟨?_,ok.unshadowed,Object.own_put ..⟩
  intro strict
  simp only [Env.assign,ok.unshadowed,ok.data,varProperty,globalWrite]

theorem Bound.keep (ok : Bound e k v) (ne : k ≠ j) (w : Objects.Value) :
    Bound (globalWrite e j w) k v :=
  ⟨ok.unshadowed,(Object.own_put_other _ ne _).trans ok.data⟩

structure Names where
  source : String
  regexp : String
  counter : String
  deriving Lean.ToExpr

def Names.s := fun (x : Names) => key x.source
def Names.r := fun (x : Names) => key x.regexp
def Names.k := fun (x : Names) => key x.counter

def Separate (x : Names) := x.s ≠ x.r ∧ x.s ≠ x.k ∧ x.r ≠ x.k

structure Registers (x : Names) (s : Text) (i k : Nat) (e : Env) : Prop where
  separate : Separate x
  input : Bound e x.s (text s)
  receiver : Bound e x.r (.object i)
  count : Bound e x.k (num k)

structure Increment (x : Names) (e t : Env) (k : Nat) : Prop where
  previous : Read e x.k (num k)
  exact : (Number.ofNat k).finiteUnits = some (false,k * 2^1074) ∧
    (Number.ofNat (k+1)).finiteUnits = some (false,k * 2^1074 + 2^1074)
  assigned : Written e x.k (num (k+1)) t

theorem Registers.increment (ok : Registers x s i k e) (small : k+1 ≤ 2^53) :
    Increment x e (globalWrite e x.k (num (k+1))) k ∧
    Registers x s i (k+1) (globalWrite e x.k (num (k+1))) := by
  obtain ⟨written,next⟩ := ok.count.write (num (k+1))
  refine ⟨⟨ok.count.read,⟨Number.natural_exact (Nat.le_of_succ_le small),?_⟩,written⟩,
    ok.separate,ok.input.keep ok.separate.2.1 _,ok.receiver.keep ok.separate.2.2 _,next⟩
  rw [Number.natural_exact small,Nat.succ_mul]

end JsProof.Test262.RegExpSweep
