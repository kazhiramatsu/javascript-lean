import Test262StringNormalMethodBorrow
import Test262StringNormalMethodInvalid
import Test262StringNormalMethodCount

/-! The guard must resolve to true. Every admitted function body
must run and every assertion must succeed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)

inductive Block where
  | borrowed (name : String) (value expected : Text)
  | rejected (s form after expected : Text)
  | counted (loop : Count)
  deriving Lean.ToExpr

def execute (h : World) : Block → Option World
  | .borrowed n s v => borrow h n s v
  | .rejected s f a v => do invoke (← rejectForm h s f) (text a) none v
  | .counted x => counted h x

inductive Executed (h : World) : Block → World → Prop where
  | borrowed : Borrowed h n s v t → Executed h (.borrowed n s v) t
  | rejected : Rejected h s f u → Invoked u (text a) none v t → Executed h (.rejected s f a v) t
  | counted : Counted h x t → Executed h (.counted x) t

theorem executed (ok : execute h x = some t) : Executed h x t := by
  cases x with
  | borrowed => exact .borrowed (borrowed ok)
  | counted => exact .counted (complete ok)
  | rejected =>
    obtain ⟨_,failed,next⟩ := Assign.bind_some_iff.mp ok
    exact .rejected (rejected failed) (invoked next)

structure Program where
  name : String
  block : Block
  deriving Lean.ToExpr

def run (p : Program) : Option World := do execute (← enter initial p.name) p.block
def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ u t, Entered initial p.name u ∧ Executed u p.block t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨u,start,next⟩ := Assign.bind_some_iff.mp hit
    exact ⟨u,t,entered start,executed next⟩

end JsProof.Test262.StringNormalMethod
