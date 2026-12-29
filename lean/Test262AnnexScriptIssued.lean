import Test262AnnexScriptRun

/-!
Recover object identity for a final switch followed only by inert declarations. If a var initializer rebinds f afterwards, the projected Script result would still point at the earlier function. Exclude those programs from this diagnostic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

/-- Among terminal switches retain only those followed, if at all,
by inert declarations. A later initializer could rebind the name. -/
def direct : Code → Bool → Bool
  | [],seen => seen
  | .declare _ :: cs,seen => direct cs seen
  | .block b :: cs,_ => direct cs (match b.form with
      | .selectedCase | .fallback => true
      | _ => false)
  | _ :: cs,_ => direct cs false

theorem issued_step (op : Step .global s c (v,t)) (prior : Option V)
    (before : seen = true → prior = get s .global .f) (tail : direct (c::cs) seen = true) :
    ∃ next, direct cs next = true ∧
      (next = true → AnnexEval.carry prior (payload published c v t) = get t .global .f) := by
  cases op with
  | declaration => exact ⟨seen,tail,before⟩
  | assign => exact ⟨false,tail,fun h => nomatch h⟩
  | check => exact ⟨false,tail,fun h => nomatch h⟩
  | capture => exact ⟨false,tail,fun h => nomatch h⟩
  | block chosen installedHere =>
    have marked : AnnexEval.carry prior (get t .global .f) = get t .global .f := by
      rw [installedHere.target];rfl
    rename_i b
    cases b with
    | mk f lit =>
      cases f <;> first
        | exact ⟨false,tail,fun h => nomatch h⟩
        | exact ⟨true,tail,fun _ => marked⟩

theorem issued (steps : Follows published .global cs prior s out)
    (before : seen = true → prior = get s .global .f) (tail : direct cs seen = true) :
    out.1 = get out.2 .global .f := by
  induction steps generalizing seen with
  | nil => exact before tail
  | cons op _ ih =>
    obtain ⟨_,next,keep⟩ := issued_step op _ before tail
    exact ih keep next

theorem Runs.identity (done : Runs published p out) (valid : p.valid = true)
    (marked : p.switch = true) (last : direct p.body false = true) :
    out.1 = get out.2 .global .f := by
  obtain ⟨_,_,_,done⟩ := done
  have top := (switch_iff.mp marked).1
  have h : p.home = .global := by rw [Program.home,top];rfl
  have trace := done.trace
  rw [h] at trace
  rw [done.global valid top]
  exact issued (seen := false) trace (fun h => nomatch h) last

def Selected (flag : Bool) (p : Program) :=
  p.valid = true ∧ p.switch = flag ∧ (flag = true → direct p.body false = true)

def selectCase (flag : Bool) (p : Program) :=
  p.valid && decide (p.switch = flag) && (!flag || direct p.body false)

theorem select_iff : selectCase flag p = true ↔ Selected flag p := by
  rw [selectCase,Selected,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true, and_assoc]
  rw [decide_eq_true_eq]
  cases flag with
  | false =>
    exact ⟨fun h => ⟨h.1,h.2.1,fun no => nomatch no⟩,
      fun h => ⟨h.1,h.2.1,.inl rfl⟩⟩
  | true =>
    exact ⟨fun h => ⟨h.1,h.2.1,fun _ => h.2.2.resolve_left (by decide)⟩,
      fun h => ⟨h.1,h.2.1,.inr (h.2.2 rfl)⟩⟩

end JsProof.Test262.AnnexScript
