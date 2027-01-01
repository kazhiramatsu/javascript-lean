import FlowClassStringConvert
import ObjectRegExpContextExec

/-! RegExpBuiltinExec search. A single matcher attempt is pure. Each
    retry is a separate VM read, with a fresh cursor and capture bank.
    Both the ordinary matcher and the context-aware compiler use this walk. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open RegExpCore (Matcher initial Hit)
variable {W : Type} {vm : System W Q R}

def scan (m : Matcher) (sticky : Bool) (i : Nat) (s : Text) : Plan W Q R (Option Hit) :=
  .read fun _ =>
    match m (initial i s) some with
    | some y => .done (some ⟨initial i s,y⟩)
    | none =>
      match s with
      | [] => .done none
      | _ :: tail => if sticky then .done none else scan m sticky (i + 1) tail

theorem scan_iff (m sticky i s) :
    Implements vm (scan m sticky i s) (fun w => some (RegExpContext.walk m sticky i s,w)) := by
  induction s generalizing i with
  | nil =>
    intro w r t
    rw [scan,Runs.read_iff,RegExpContext.walk]
    cases m (initial i []) some <;> exact Implements.done _
  | cons u rest ih =>
    intro w r t
    rw [scan,Runs.read_iff,RegExpContext.walk]
    cases m (initial i (u :: rest)) some with
    | some => exact Implements.done _
    | none =>
      cases sticky
      · exact ih _
      · exact Implements.done _

def choose (p : RegExpCore.Code) (m : Matcher) (s : Text) (n : Number) :
    Plan W Q R (Option Hit) :=
  let i := p.start n
  if i ≤ s.length then scan m p.sticky i (s.drop i) else .done none

theorem standard (p s n) :
    Implements vm (choose p (RegExpCore.compile p.fold p.pattern) s n)
      (fun h => some (p.seek s n,h)) := by
  intro w r t
  dsimp only [choose,RegExpCore.Code.seek]
  by_cases within : p.start n ≤ s.length
  · rw [ite_eq_left within,ite_eq_left within,← RegExpContext.standard]
    exact scan_iff ..
  rw [ite_eq_right within,ite_eq_right within]
  exact Implements.done _

theorem context (p : RegExpContext.Rule) (s n) :
    Implements vm (choose p.header (RegExpContext.compile s p.modes p.body) s n)
      (fun h => some (p.search s n,h)) := by
  intro w r t
  dsimp only [choose,RegExpContext.Rule.search]
  by_cases within : p.header.start n ≤ s.length
  · rw [ite_eq_left within,ite_eq_left within]
    exact scan_iff ..
  rw [ite_eq_right within,ite_eq_right within]
  exact Implements.done _

theorem selected {p : RegExpCore.Code} {s n h r t} :
    Runs vm (choose p (RegExpCore.compile p.fold p.pattern) s n) h r t ↔
      p.Selected s n r ∧ h = t := by
  rw [standard,Option.some.injEq,Prod.mk.injEq,RegExpCore.seek_iff]

theorem contextual {p : RegExpContext.Rule} {s n h r t} :
    Runs vm (choose p.header (RegExpContext.compile s p.modes p.body) s n) h r t ↔
      p.Selected s n r ∧ h = t := by
  rw [context,Option.some.injEq,Prod.mk.injEq,RegExpContext.search_iff]

end JsProof.Flow.PatternActions
