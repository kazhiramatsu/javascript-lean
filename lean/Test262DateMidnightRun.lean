import Test262DateMidnightRead

/-! The second construction leaves the first receiver and every
inherited property unchanged. The two identities remain distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateMidnight
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (world table)
open DateSetter (Birth)
open DateFields (result)

def check (p : Program) := (run p.localGroup).isSome && (run p.utcGroup).isSome

def Verified (p : Program) : Prop :=
  ∃ a i t b j u, DateSetter.New table 43 (world ()) p.localGroup.birth i (.finite a) t ∧
    Reads p.localGroup t i a ∧ DateSetter.New table 43 t p.utcGroup.birth j (.finite b) u ∧
    Reads p.utcGroup u j b ∧ i ≠ j ∧ DateRealm.Holds table.realm u i (.finite a) ∧
    DateStatic.Ready table 43 u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true] at ok
  cases a : run p.localGroup with
  | none => rw [a] at ok; cases ok.1
  | some x =>
    cases b : run p.utcGroup with
    | none => rw [b] at ok; cases ok.2
    | some y =>
      obtain ⟨i,t,first,live,left⟩ := visit (DateStatic.Example.ready ()) a
      obtain ⟨j,u,second,post,right⟩ := visit live b
      refine ⟨x,i,t,y,j,u,first,left,second,right,?_,
        DateSetter.keep (r:=table) left.receiver second.allocate.extendsOld,post⟩
      intro eq
      have seen := left.receiver.node
      rw [eq,second.allocate.fresh] at seen
      cases seen

end JsProof.Test262.DateMidnight
