import Test262ArrowCaptureEach

/-!
Normalize the complete observation vector as in the ordinary arguments
profile. A separate theorem computes that vector for every admitted program
using the allocation, dispatch and callback rules. Receiver calls require
the original object identity at every position of the input sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

abbrev Mode := Destructuring.Write.Modes

inductive Program where
  | each (element expected : Nat)
  | arguments
  | shadow (first second expected : Nat)
  | stored (yes no expected : Nat)
  | immediate (calls constructed : Nat)
  | receivers (ways : List Dispatch)
  deriving Repr, Lean.ToExpr

def Program.mode : Program → Mode
  | .shadow .. => .sloppy
  | _ => .both

def collect (h : Store) (i : ObjectId) (other : V) : List Dispatch → Option (List V × Store)
  | [] => some ([],h)
  | way::ways => do
    let (x,t) ← run h i other way
    let (xs,u) ← collect t i other ways
    pure (x::xs,u)

theorem Active.collect {h i} (s : Active h i .receiver) (other : V) (ways : List Dispatch) :
    ∃ u, ArrowCapture.collect h i other ways =
        some (List.replicate ways.length (.object i),u) ∧
      methods h i other ways = some u ∧ Active u i .receiver := by
  induction ways generalizing h with
  | nil => exact ⟨h,rfl,rfl,s⟩
  | cons way rest ih =>
    obtain ⟨u,seen,ok,kept⟩ := ih (s.after way)
    have one := s.run other way (v := .object i) rfl
    exact ⟨u,repack one (repack seen rfl),repack one (repack (permit rfl) ok),kept⟩

def execute (strict : Bool) : Program → Option (List V)
  | .each n _ => do pure [num (← Each.run n)]
  | .arguments => do pure [flag (← Arguments.same strict [])]
  | .shadow x y _ => do
    guard (strict = false)
    pure [← Arguments.shadow x y]
  | .stored yes no _ => do
    let (.normal (.object i),h) ← construct false (.conditional yes no) | none
    let (v,_) ← run h i .undef .method
    pure [v]
  | .immediate _ _ => do
    let (x,y) ← Target.run strict
    pure [num x,num y]
  | .receivers ways => do
    let (.normal (.object i),h) ← construct true .receiver | none
    let (vs,_) ← collect h i (.object otherId) ways
    pure vs

def Program.actual : Program → List V
  | .each .. => [num 1]
  | .arguments => [flag true]
  | .shadow _ second _ => [num second]
  | .stored yes _ _ => [num yes]
  | .immediate .. => [num 2,num 1]
  | .receivers ways => List.replicate ways.length (.object (createdId true))

def Program.required : Program → List V
  | .each _ n | .shadow _ _ n | .stored _ _ n => [num n]
  | .arguments => [flag true]
  | .immediate x y => [num x,num y]
  | .receivers ways => List.replicate ways.length (.object (createdId true))

theorem runs (strict p) (mode : (Program.mode p).includes strict = true) :
    execute strict p = some p.actual := by
  cases p with
  | each n _ => exact repack (Each.counted n) rfl
  | arguments => exact repack (Arguments.same_true strict []) rfl
  | shadow x y _ =>
    cases strict with
    | false => exact repack (permit rfl) (repack (Arguments.escapes x y) rfl)
    | true => cases mode
  | stored yes no _ =>
    have active := active false (.conditional yes no)
    exact repack (constructed false (.conditional yes no)).1
      (repack (active.new_target .undef .method) rfl)
  | immediate => exact repack (Target.counted strict) rfl
  | receivers ways =>
    obtain ⟨u,values,_,_⟩ := (active true .receiver).collect (.object otherId) ways
    exact repack (constructed true .receiver).1 (repack values rfl)

def check (p : Program) := decide (p.actual = p.required)

theorem normalized {p} : check p = true ↔ p.actual = p.required :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem check_iff {p strict} (mode : (Program.mode p).includes strict = true) :
    check p = true ↔ execute strict p = some p.required := by
  rw [normalized,runs strict p mode,Option.some.injEq]

end JsProof.Test262.ArrowCapture
