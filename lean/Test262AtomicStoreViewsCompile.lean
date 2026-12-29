import Test262AtomicStoreViewsNormalize

/-!
The complete array expression is evaluated before the first store. A checked family of scalar conversions specializes each iteration to three instructions with two observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

def prepare : List Expr → Option (List Item)
  | [] => some []
  | x::xs => do
    let a ← x.eval
    let tail ← prepare xs
    pure (a::tail)

inductive Prepared : List Expr → List Item → Prop where
  | nil : Prepared [] []
  | cons : Expr.eval x = some a → Prepared xs q → Prepared (x::xs) (a::q)

theorem prepare_iff : prepare xs = some q ↔ Prepared xs q := by
  constructor
  · induction xs generalizing q with
    | nil => intro ok; cases ok; exact .nil
    | cons x xs ih =>
      intro ok
      obtain ⟨a,first,rest⟩ := unpack ok
      obtain ⟨_,tail,done⟩ := unpack rest
      cases done
      exact .cons first (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => exact repack first (repack ih rfl)

theorem Prepared.count (ok : Prepared xs q) : q.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

structure Body where
  big : Bool
  storeLabel : Text
  readLabel : Text
  deriving Lean.ToExpr, Repr

def Body.one (b : Body) (t s : Scalar) (tail : List Instruction) : List Instruction :=
  .shared 3 (.write true t) (.literal t b.storeLabel) ::
  .sample s :: .shared 3 (.read false) (.control b.readLabel) :: tail

def compile (b : Body) : List Item → Option (List Instruction)
  | [] => some []
  | x::xs => do
    let (t,s) ← x.reduce b.big
    let rest ← compile b xs
    pure (b.one t s rest)

inductive Assigned (b : Body) : List Item → List Instruction → Prop where
  | nil : Assigned b [] []
  | cons : Worked b.big x t s → Assigned b xs rest →
      Assigned b (x::xs) (b.one t s rest)

theorem compile_iff : compile b q = some code ↔ Assigned b q code := by
  constructor
  · induction q generalizing code with
    | nil => intro ok; cases ok; exact .nil
    | cons x xs ih =>
      intro ok
      obtain ⟨⟨t,s⟩,first,rest⟩ := unpack ok
      obtain ⟨_,tail,done⟩ := unpack rest
      cases done
      exact .cons (worked_iff.mp first) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => exact repack (worked_iff.mpr first) (repack ih rfl)

theorem Assigned.count (ok : Assigned b q code) :
    (code.filter Instruction.assertion).length = 2 * q.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.length_cons,Nat.mul_succ,← ih]
    rfl

structure Program where
  loop : Body
  values : List Expr
  boundary : AtomicViews.Boundary
  deriving Lean.ToExpr, Repr

def Program.target (p : Program) (code : List Instruction) : AtomicViews.Program :=
  ⟨p.loop.big,code,p.boundary⟩

def Program.probes (p : Program) := (AtomicViews.kinds p.loop.big).length *
  (2*p.values.length + AtomicViews.generators.length)

theorem count (p : Program) (init : Prepared p.values q)
    (code : Assigned p.loop q out) : (p.target out).probes = p.probes := by
  unfold Program.target Program.probes AtomicViews.Program.probes
  dsimp only
  rw [code.count,init.count]

end JsProof.Test262.AtomicStoreViews
