import Test262StringPatternCursorWrite
import Test262StringPatternLoop

/-! Every operation uses the same retained RegExp and receives the
heap returned by the preceding operation. For the accepted non-sticky
patterns the observed final lastIndex is zero for a global match and
the original index otherwise. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPatternCursor
open Values (Datum Text)
open StringScripts (World)
open StringPatternValues
open Objects.RegExpExec (lastKey)

structure Program where
  entries : List Datum
  subject : Text
  regexp : RegExpSyntax.Literal
  cursor : Option Position
  operations : List Operation
  deriving Lean.ToExpr

def usesSaved : Operation → Bool
  | .one r => match r.regexp with | .localVar => true | _ => false
  | .each .localVar => true
  | _ => false

def target (p : Program) (n : Nat) := if p.regexp.code.global then 0 else n

def allowed (p : Program) :=
  StringPattern.charRange p.subject && p.subject.length ≤ 192 &&
  !p.regexp.code.sticky && !p.operations.isEmpty && p.operations.all usesSaved

def execute (p : Program) : Option World := do
  guard (allowed p)
  let (a,h) ← literal initial p.entries
  let (r,t) := StringPattern.create p.regexp h
  let (n,u) ← put t r.context.id p.subject p.cursor
  guard (observe u r.context.id n)
  let out ← run ⟨p.subject,some a,some r⟩ u p.operations
  guard (observe out r.context.id (target p n))
  return out

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  allowed p = true ∧ ∃ a h r t n u out, Allocated initial p.entries a h ∧
    StringPattern.Created p.regexp h r t ∧ Written t r.context.id p.subject p.cursor n u ∧
    Read u r.context.id lastKey (indexValue n) ∧
    Runs ⟨p.subject,some a,some r⟩ u p.operations out ∧
    Read out r.context.id lastKey (indexValue (target p n))

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some out =>
    obtain ⟨_,inside,rest⟩ := Objects.Assign.bind_some_iff.mp res
    obtain ⟨⟨a,h⟩,arr,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨⟨n,u⟩,start,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨_,before,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨v,done,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨_,after,_⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨GeneratorMeta.guarded inside,a,h,_,_,n,u,v,allocated arr,
      StringPattern.created p.regexp h,written start,observed (GeneratorMeta.guarded before),
      runs done,observed (GeneratorMeta.guarded after)⟩

end JsProof.Test262.StringPatternCursor
