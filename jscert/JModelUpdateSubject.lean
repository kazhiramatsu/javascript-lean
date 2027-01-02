import FlowClassUpdate
import FlowObjectAccept
import Test262Update

/-!
Both prefix and postfix operators use the shared update compiler. It
keeps a single reference through conversion, write and result selection.
A plain read uses the same locator without attempting a write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Postfix
open Test262 Test262.Update
open GeneratorMeta (V)
open ObjectBox (World State)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
open Objects.Update (Operation)

variable {Q R : Type} {sys : System World Q R}
  {h t : World} {v : V}

abbrev Code (Q R : Type) := Plan World Q R

def see {A : Type} (read : World → Option A) : Code Q R A :=
  .read fun s =>
    match read s with
    | none => .blocked "unsupported update operand"
    | some x => .done x

theorem seen {A : Type} {f : World → Option A} {x : A} :
    Runs sys (see f) h x t ↔ f h = some x ∧ h = t := by
  rw [see,Runs.read_iff]
  cases f h with
  | none =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨bad,_⟩
      cases bad
  | some a => rw [Runs.done_iff,Option.some.injEq]

def change (op : Operation) (lhs : Target) : Code Q R (Objects.Completion V) :=
  Flow.UpdateExpr.compile (actions lhs) (Flow.UpdateExpr.parts (actions lhs)) op

theorem changed {op : Operation} {lhs : Target} {out : Objects.Completion V} :
    Runs sys (change op lhs) h out t ↔ Objects.Update.Executes (actions lhs) op h (out,t) :=
  Flow.UpdateExpr.compile_iff Flow.UpdateExpr.matches_parts

def source : Subject → Code Q R V
  | .read lhs => (see fun h => target h lhs).bind fun ref => see fun h => load h ref
  | .update op lhs => normal (change op lhs) .done

theorem evaluated {s : Subject} : Runs sys (source s) h v t ↔ Evaluates h s v t := by
  cases s with
  | read lhs =>
    rw [source,Runs.bind_iff]
    constructor
    · rintro ⟨r,u,first,last⟩
      obtain ⟨located,rfl⟩ := seen.mp first
      obtain ⟨got,rfl⟩ := seen.mp last
      exact .read located got
    · intro ok
      cases ok with
      | read a b => exact ⟨_,_,seen.mpr ⟨a,rfl⟩,seen.mpr ⟨b,rfl⟩⟩
  | update op lhs =>
    rw [source,normal_iff]
    constructor
    · rintro ⟨x,u,one,last⟩
      cases last
      exact .update (changed.mp one)
    · intro ok
      cases ok with
      | update step => exact ⟨_,_,changed.mpr step,.done⟩

def observe (e : Update.Expr) : Code Q R V :=
  (source e.term).bind fun x => see fun _ => view e.testNaN x

theorem viewed {e : Update.Expr} : Runs sys (observe e) h v t ↔ Viewed h e v t := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,term,result⟩
    obtain ⟨ok,rfl⟩ := seen.mp result
    exact ⟨x,evaluated.mp term,ok⟩
  · rintro ⟨x,term,ok⟩
    exact ⟨x,t,evaluated.mpr term,seen.mpr ⟨ok,rfl⟩⟩

end JsProof.JSCert.Registered.Postfix
