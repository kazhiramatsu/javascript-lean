import ObjectIntlTemporalStylePlan

/-!
All 120 combinations. An incompatible single style yields no
pattern. In a combined request each partial-date or time recipe
has exactly the same visible fields as the corresponding single
request. Equality of final best-fit text needs locale agreement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)

def target (s : Shape) (r : Request) :=
  if applicable s r then some (relevant s r) else none

theorem selected (s : Shape) (r : Request) :
    (project s r).map Plan.fields = target s r := by
  cases r with
  | date d => cases s <;> cases d <;> kernel_rfl
  | time t => cases s <;> cases t <;> kernel_rfl
  | both d t => cases s <;> cases d <;> cases t <;> kernel_rfl

def shortened (s : Shape) (d t : Style) : Request :=
  match s with
  | .dateTime => .both d t
  | .time => .time t
  | _ => .date d

theorem sameFields (s d t) :
    (project s (.both d t)).map Plan.fields =
      (project s (shortened s d t)).map Plan.fields := by
  rw [selected,selected]
  cases s <;> rfl

theorem combined (s d t) :
    project s (.both d t) = some (adjust s (.both d t)) := by cases s <;> rfl

theorem ignored (s r) (p : Plan) (hit : project s r = some p) :
    p.fields = relevant s r := by
  have ok := selected s r
  rw [hit,Option.map_some,target] at ok
  cases live : applicable s r with
  | false => rw [live] at ok;cases ok
  | true => rw [live] at ok;exact Option.some.inj ok

end JsProof.Objects.Intl.TemporalStyle
