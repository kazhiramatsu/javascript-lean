import Test262ArgumentsRules

/-! A single ordinary call with a captured outer object. The live
arguments object provides the descriptor fields to defineProperties.
The existing arguments machine models strict and sloppy frames. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBagArguments
open Objects
open ArgumentScripts (Frame Steps setup execute execute_iff)
open DescriptorScripts (actuals bindName scalarValue fresh)
open Objects.Assign (bind_some_iff)

structure Call where
  target : String
  code : ArgumentScripts.Program
  deriving Lean.ToExpr, Repr

abbrev Program := List Call

def run (strict helper : Bool) (q : Call) : Option Frame := do
  let (.normal (.object obj),h) ← DescriptorScripts.eval fresh .literal | none
  let values ← q.code.args.mapM scalarValue
  let (.normal (.object id),s) ← actuals (bindName h q.target (.object obj)) values | none
  execute strict helper (setup strict q.code values s id) q.code.body

def Ran (strict helper : Bool) (q : Call) (t : Frame) :=
  ∃ obj h values id s,
    DescriptorScripts.eval fresh .literal = some (.normal (.object obj),h) ∧
    q.code.args.mapM scalarValue = some values ∧
    actuals (bindName h q.target (.object obj)) values = some (.normal (.object id),s) ∧
    t.id = id ∧ Steps strict helper (setup strict q.code values s id) q.code.body t

theorem run_iff {strict helper q t} : run strict helper q = some t ↔ Ran strict helper q t := by
  unfold run Ran
  constructor
  · intro ok
    obtain ⟨⟨obj,h⟩,init,ok⟩ := bind_some_iff.mp ok
    cases obj with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨vs,values,ok⟩ := bind_some_iff.mp ok
        obtain ⟨⟨out,s⟩,frame,ok⟩ := bind_some_iff.mp ok
        cases out with
        | normal v =>
          cases v with
          | object id =>
            have steps := execute_iff.mp ok
            exact ⟨i,h,vs,id,s,init,values,frame,steps.identity,steps⟩
          | _ => cases ok
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨i,h,vs,id,s,init,values,frame,_,steps⟩
    exact bind_some_iff.mpr ⟨_,init,bind_some_iff.mpr ⟨_,values,
      bind_some_iff.mpr ⟨_,frame,execute_iff.mpr steps⟩⟩⟩

theorem strict_unmapped {helper q t} (ok : Ran true helper q t) : t.links = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,steps⟩ := ok
  cases eq : t.links with
  | nil => rfl
  | cons l ls =>
    have lost := steps.no_relink (l := l) (by
      change l ∉ ([] : List ArgumentScripts.Link)
      intro mem;cases mem)
    rw [eq] at lost
    exact False.elim (lost (.head _))

def check (helper : Bool) : Program → Bool
  | [q] => (run false helper q).isSome && (run true helper q).isSome
  | _ => false

def Verified (helper : Bool) (p : Program) :=
  ∃ q, p = [q] ∧ ∀ strict, ∃ t, Ran strict helper q t

theorem verified {helper p} (ok : check helper p = true) : Verified helper p := by
  obtain _|⟨q,tail⟩ := p
  · cases ok
  cases tail with
  | cons _ _ => cases ok
  | nil =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨q,rfl,?_⟩
    intro strict
    have valid : (run strict helper q).isSome = true := by
      cases strict
      · exact a
      · exact b
    cases done : run strict helper q with
    | none => rw [done] at valid;cases valid
    | some t => exact ⟨t,run_iff.mp done⟩

end JsProof.Test262.DescriptorBagArguments
