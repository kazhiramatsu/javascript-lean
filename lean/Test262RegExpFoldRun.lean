import Test262RegExpFoldTest

/-! Reuse the shared source and query representation. Every new
literal is compiled from its original pattern and flags. Subsequent
queries and bindings preserve the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFold
open RegExpModifier (Case initial)
open StringFlags (Realm)
abbrev Program := RegExpModifier.Program

def execute : Realm → Program → Option Realm
  | r,[] => some r
  | r,c :: cs => do
    let (p,i,u) ← createRx r c.source
    let h ← tests p i u.heap c.queries
    execute {u with heap := h} cs

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | next {c : Case} : Entered r c.source p i u → Tested u.scope p i u.heap c.queries h →
      Ran {u with heap := h} cs t → Ran r (c :: cs) t

theorem executed (ok : execute r cs = some t) : Ran r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨⟨p,i,u⟩,made,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨h,calls,tail⟩ := Objects.Assign.bind_some_iff.mp rest
    have entry := entered made
    exact .next entry (tested entry.flags calls) (ih tail)

def check (p : Program) := (execute initial p).isSome
def Verified (p : Program) := ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute initial p with
  | none => rw [check,hit] at ok;cases ok
  | some r => exact ⟨r,executed hit⟩

end JsProof.Test262.RegExpFold
