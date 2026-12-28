import Test262FunctionAliasSlot
import Test262FunctionReturnRun

/-!
Observable Script results are computed by the shared call and construction operations. Strictness controls only the presence of undeclared global assignments and arguments aliases in this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)
open FunctionReturn (World State Frame enter Env setup putAt readAt create initial)

open ObjectArgument (Field Scalar)
abbrev Mode := FunctionReturn.Mode

inductive Program
  | name (value : Nat) (expected : Text)
  | chain (more : Nat)
  | argument (field : Field) (x : Scalar)
  | copy (fixed : Bool) (form : Form) (a b suffix ea eb : Text)
  | alias (form : Form) (shared : Bool) (n : Nat) (value global expected : Text) (slot : Nat)
  | expression (kind : PrivateName.Kind) (expected : Nat)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .copy false .. => .sloppy
  | _ => .both

def functionType (n : Nat) (strict : Bool) : Option V := do
  let (f,t) := FunctionReturn.declare (base {}) "f1" ⟨.constant (num n),strict,[]⟩
  let _ ← FunctionReturn.bodyAt f t.extra.functions
  pure (str "function")

def nest (more : Nat) : Option (List V) := do
  let (.normal (some v),_) ← Nest.code (more+1) FunctionNew.start | none
  pure [v]

def execute (strict : Bool) : Program → Option (List V)
  | .name n _ => do pure [← functionType n strict]
  | .chain n => nest n
  | .argument field x => do pure [← ObjectArgument.run strict field x.value]
  | .copy fixed form a b suffix .. => Copy.run fixed form strict a b suffix
  | .alias _ shared n s .. => Slot.run strict shared (num n) (Copy.text s)
  | .expression k _ => PrivateName.run strict k

def Program.actual : Program → List V
  | .name .. => [str "function"]
  | .chain _ => [.undef]
  | .argument _ x => [x.value]
  | .copy _ _ a b .. => [num 1,num 2,Copy.text a,Copy.text b]
  | .alias _ shared n s .. => [if shared then Copy.text s else str "undefined",Copy.text s,num n]
  | .expression k _ => PrivateName.results k

def Program.required : Program → List V
  | .name _ expected => [Copy.text expected]
  | .chain _ => [.undef]
  | .argument _ x => [x.value]
  | .copy _ _ _ _ _ a b => [num 1,num 2,Copy.text a,Copy.text b]
  | .alias _ _ _ _ g y n => [Copy.text g,Copy.text y,num n]
  | .expression .replacement n => [str "undefined",.undef,num n,str "undefined"]
  | .expression _ n => [str "undefined",num n,str "undefined"]

/-- The argument-write guard must repeat its literal exactly, checked
in the source grammar before any magnitude conversion. -/
def check (p : Program) :=
  match p with
  | .argument .. => true
  | _ => decide (p.actual = p.required)

theorem run (strict p) (ok : (Program.mode p).includes strict = true) :
    execute strict p = some p.actual := by
  cases p with
  | name _ _ => rfl
  | chain n => exact repack (Nest.complete n FunctionNew.start) rfl
  | argument field x =>
    exact repack (ObjectArgument.reaches_caller strict field x.value).2.2.2 rfl
  | copy fixed form a b suffix _ _ =>
    apply Copy.both
    cases fixed
    · right; cases strict <;> first | rfl | cases ok
    · left; rfl
  | alias _ shared n s _ _ _ => exact (Slot.retained strict shared (num n) (Copy.text s)).2.2.2.2.2.2.2
  | expression k _ => exact PrivateName.outputs strict k

theorem normalized {p} : check p = true ↔ p.actual = p.required := by
  cases p with
  | argument _ _ => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | _ => exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem check_iff {strict p} (mode : (Program.mode p).includes strict = true) :
    check p = true ↔ execute strict p = some p.required := by
  rw [run strict p mode,Option.some.injEq]
  exact normalized

theorem strict_unbound (f a b suffix x y) :
    execute true (.copy false f a b suffix x y) = none := by
  cases f <;> rfl

end JsProof.Test262.FunctionAlias
