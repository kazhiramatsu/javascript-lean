import Test262DynamicTiming

/-!
Fresh host request ids are allocated in evaluation order. Only the order of rejected ids in the pending host notification list can vary between these six delivery histories. No fallback module source can turn a refused request into a namespace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicTiming
open DynamicActive
open Values (Text)
open DynamicSyntax (Tail)

def order (o : Order) := list resolved (refused 1) (refused 2) o

def final (o : Order) : Tasks :=
  (order o).foldl (fun s r => s.notify r.id [] r.result) ({} : Tasks).alloc.alloc.alloc

def rejected : Order → List Nat
  | .abc | .bac | .bca => [2,1]
  | .acb | .cab | .cba => [1,2]

structure Settled (t : Tasks) : Prop where
  first : t.lookup 0 = some (.settled (.fulfilled (.object 0)))
  second : t.lookup 1 = some (.settled (.rejected (.object 2)))
  third : t.lookup 2 = some (.settled (.rejected (.object 3)))
  refused : t.unhandled = [1,2] ∨ t.unhandled = [2,1]
  count : t.unhandled.length = 2

theorem arrival (text : Text) (x y z : Tail) (o : Order) :
    Finishes (layered text x y z) (order o) (final o) ∧
      Settled (final o) ∧ (final o).unhandled = rejected o := by
  have any : ∀ ord, (final ord).unhandled = [1,2] ∨ (final ord).unhandled = [2,1] := by
    intro ord
    cases ord <;> first | exact .inl rfl | exact .inr rfl
  cases o <;> exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,any _,rfl⟩,rfl⟩

theorem complete (text : Text) (x y z : Tail) {arrivals : List Reply}
    (h : List.Perm arrivals [resolved,refused 1,refused 2]) :
    ∃ t, Finishes (layered text x y z) arrivals t ∧ Settled t := by
  obtain ⟨o,rfl⟩ := exhaustive h
  exact ⟨final o,(arrival text x y z o).1,(arrival text x y z o).2.1⟩

theorem same_disposition {text : Text} {x y z : Tail} {a b : List Reply} {s t : Tasks}
    (left : List.Perm a [resolved,refused 1,refused 2])
    (right : List.Perm b [resolved,refused 1,refused 2])
    (run : Finishes (layered text x y z) a s)
    (other : Finishes (layered text x y z) b t) :
    s.lookup 0 = t.lookup 0 ∧ s.lookup 1 = t.lookup 1 ∧ s.lookup 2 = t.lookup 2 ∧
      s.unhandled.length = t.unhandled.length := by
  obtain ⟨_,first,L⟩ := complete text x y z left
  obtain ⟨_,second,R⟩ := complete text x y z right
  cases Option.some.inj (first.settled.symm.trans run.settled)
  cases Option.some.inj (second.settled.symm.trans other.settled)
  exact ⟨L.first.trans R.first.symm,L.second.trans R.second.symm,L.third.trans R.third.symm,
    L.count.trans R.count.symm⟩

end JsProof.Test262.DynamicTiming
