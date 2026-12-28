import Test262RegExpCopyCreate

/-! NewTarget forces allocation. Each new test sequence acts on the
second receiver, including when the overriding flags change lastIndex
behavior or leave embedded flag edits inside the pattern untouched. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCopy
open Objects
open StringFlags (Realm Scope)
open RegExpModifier (Query tests Tested tested)

structure Case where
  request : Request
  queries : List Query
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := List Case

def execute : Realm → Program → Option Realm
  | r,[] => some r
  | r,c :: cs => do
    let a ← copied r c.request
    let h ← tests a.second a.j a.final.heap c.queries
    execute {a.final with heap := h} cs

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | next {c : Case} : Cloned r c.request a →
      Tested a.final.scope a.second a.j a.final.heap c.queries h →
      Ran {a.final with heap := h} cs t → Ran r (c :: cs) t

theorem executed (ok : execute r cs = some t) : Ran r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨a,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,calls,tail⟩ := Assign.bind_some_iff.mp rest
    have entry := cloned made
    exact .next entry (tested entry.target.flags calls) (ih tail)

theorem undefined_pattern (scope : Scope) (h : StringScripts.World) :
    StringFlags.isRegExp scope h .undef = StringFlags.isRegExp scope h (.primitive (.text [])) ∧
    RegExpConstructor.convert (RegExpMatch.nativeOps scope 0 none) h .undef =
      RegExpConstructor.convert (RegExpMatch.nativeOps scope 0 none) h (.primitive (.text [])) :=
  ⟨rfl,rfl⟩

def check (p : Program) := (execute RegExpModifier.initial p).isSome
def Verified (p : Program) := ∃ t, Ran RegExpModifier.initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute RegExpModifier.initial p with
  | none => rw [check,hit] at ok;cases ok
  | some r => exact ⟨r,executed hit⟩

end JsProof.Test262.RegExpCopy
