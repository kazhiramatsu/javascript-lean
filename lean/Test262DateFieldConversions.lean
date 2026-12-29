import Test262DateFieldBindings
import Test262DateFieldsCalendar

/-!
No log fragments are synthesized from property names. The string and
numeric result both come from the body of the resolved method. Check
the UTF-16 length after every append, before entering the next method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldLog
open Objects Objects.Dates
open Values (Text)
open Objects.Assign (bind_some_iff)
open DateFieldRealm (ops second)

def result (b : Binding) := Epoch.finite b.result

def admissible (s : Text) := decide (s.length ≤ 9007199254740991) && s.all (fun n => decide (n < 65536))

theorem representable {s} (ok : admissible s = true) : Text.Representable s := by
  obtain ⟨bound,units⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,of_decide_eq_true bound⟩
  clear ok bound
  induction s with
  | nil => intro _ h; cases h
  | cons a s ih =>
    rw [List.all_cons] at units
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp units
    intro x member
    cases member with
    | head => exact of_decide_eq_true head
    | tail _ h => exact ih tail x h

def append (b : Binding) : DateFieldRealm.Handler Text :=
  fun h => (.normal (result b).value,{h with extra := h.extra ++ b.message})

def next (w : State) (b : Binding) := log w (w.heap.extra ++ b.message)

structure Invoked (w : State) (env : Env) (x : String) (v : Epoch) (t : State) : Prop where
  dispatch : ∃ a, resolve x env = some a ∧ DateFieldRealm.Handle w a.receiver a.function ∧
    Conversion.Exotic.Converts (ops a.receiver a.function (append a.code)) 0
      w.heap (some .number) (.object a.receiver) (.normal v.value,t.heap) ∧
    t = next w a.code ∧ v = result a.code
  fits : Text.Representable t.heap.extra
  number : numeric v.value t = some (.normal v,t)

inductive Steps (env : Env) : State → List String → List Epoch → State → Prop where
  | done : Steps env w [] [] w
  | more : Invoked w env x v t → Steps env t xs vs u → Steps env w (x::xs) (v::vs) u

def run (env : Env) : State → List String → Option (List Epoch × State)
  | w,[] => some ([],w)
  | w,x::xs => do
    let a ← resolve x env
    let t := next w a.code
    guard (admissible t.heap.extra && (result a.code).safe)
    let (vs,u) ← run env t xs
    return (result a.code::vs,u)

theorem ran {env w xs vs u} (pre : Live env w) (ok : run env w xs = some (vs,u)) :
    Steps env w xs vs u ∧ Live env u := by
  induction xs generalizing w vs with
  | nil => cases ok;exact ⟨.done,pre⟩
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨a,found,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,guarded,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨more,t⟩,tail,ok⟩ := bind_some_iff.mp ok
    cases ok
    obtain ⟨fits,safe⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded guarded)
    have entry := pre.2 x a found
    obtain ⟨rest,last⟩ := ih (live_log pre _) tail
    have invoked : Invoked w env x (result a.code) (next w a.code) :=
      ⟨⟨a,found,entry,second pre.1 entry (append a.code),rfl,rfl⟩,
        representable fits,numeric_exact safe _⟩
    exact ⟨.more invoked rest,last⟩

end JsProof.Test262.DateFieldLog
