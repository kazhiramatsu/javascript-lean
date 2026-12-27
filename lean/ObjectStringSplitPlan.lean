import ObjectStringSplit

/-! ECMA-262 (2025) §22.1.3.23 steps 3–5. The conversion machine
threads the ordinary heap through receiver, limit and separator, in
that order. Only the undefined sentinel omits the limit conversion.
The limit of zero is tested after separator conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.SplitOrder
open Values (Text Number Datum)

def last (sep : Value) := Plan.ask (.text sep) (fun q => .done (.text q))
def middle (sep lim : Value) :=
  if lim = .undef then last sep else Plan.ask (.number lim) (fun _ => last sep)
def plan (r sep lim : Value) := Plan.ask (.text r) (fun _ => middle sep lim)

variable {S : Type} {ops : Ops S} {h t u w : Heap S}
variable {r sep lim : Value} {s q : Text} {x : Number} {d : Datum} {es : List Event}

theorem last_iff :
    (last sep).run ops u = some ⟨.normal d,w,es⟩ ↔
      ∃ q, toText ops u sep = some (.normal q,w) ∧ d = .text q ∧
        es = [.text sep (.normal q)] := by
  rw [last,normal_ask_iff]
  constructor
  · rintro ⟨q,w',rest,read,done,trace⟩
    cases done
    exact ⟨q,read,rfl,trace⟩
  · rintro ⟨q,read,rfl,rfl⟩
    exact ⟨q,w,[],read,rfl,rfl⟩

inductive Numeric (ops : Ops S) (h : Heap S) : Value → Option Number → Heap S → Prop where
  | default : Numeric ops h .undef none h
  | given {lim : Value} {x : Number} {u : Heap S} : lim ≠ .undef → toNumber ops h lim = some (.normal x,u) →
      Numeric ops h lim (some x) u

def event (lim : Value) : Option Number → List Event
  | none => []
  | some x => [.number lim (.normal x)]

theorem middle_iff :
    (middle sep lim).run ops t = some ⟨.normal d,w,es⟩ ↔
      ∃ n u q, Numeric ops t lim n u ∧ toText ops u sep = some (.normal q,w) ∧
        d = .text q ∧ es = event lim n ++ [.text sep (.normal q)] := by
  constructor
  · intro ok
    rw [middle] at ok
    split at ok
    next eq =>
      subst lim
      obtain ⟨q,read,result,trace⟩ := last_iff.mp ok
      exact ⟨none,t,q,.default,read,result,trace⟩
    next defined =>
      obtain ⟨n,u,rest,converted,tail,rfl⟩ := normal_ask_iff.mp ok
      obtain ⟨q,read,result,rfl⟩ := last_iff.mp tail
      exact ⟨some n,u,q,.given defined converted,read,result,rfl⟩
  · rintro ⟨n,u,q,step,read,rfl,rfl⟩
    cases step with
    | default => exact last_iff.mpr ⟨q,read,rfl,rfl⟩
    | given ok converted =>
      rw [middle,ite_eq_right ok]
      exact normal_ask_iff.mpr ⟨_,u,_,converted,last_iff.mpr ⟨q,read,rfl,rfl⟩,rfl⟩

theorem normal_iff :
    (plan r sep lim).run ops h = some ⟨.normal d,w,es⟩ ↔
      ∃ s t n u q, toText ops h r = some (.normal s,t) ∧ Numeric ops t lim n u ∧
        toText ops u sep = some (.normal q,w) ∧ d = .text q ∧
        es = .text r (.normal s) :: (event lim n ++ [.text sep (.normal q)]) := by
  rw [plan,normal_ask_iff]
  constructor
  · rintro ⟨s,t,rest,subject,more,rfl⟩
    obtain ⟨n,u,q,step,read,result,rfl⟩ := middle_iff.mp more
    exact ⟨s,t,n,u,q,subject,step,read,result,rfl⟩
  · rintro ⟨s,t,n,u,q,subject,step,read,rfl,rfl⟩
    exact ⟨s,t,_,subject,middle_iff.mpr ⟨n,u,q,step,read,rfl,rfl⟩,rfl⟩

theorem limit_throws (ok : lim ≠ .undef) (first : toText ops h r = some (.normal s,t))
    (second : toNumber ops t lim = some (.throwValue e,u)) (sep : Value) :
    (plan r sep lim).run ops h =
      some ⟨.throwValue e,u,[.text r (.normal s),.number lim (.throwValue e)]⟩ := by
  apply Executes.run
  refine .next (r:=.text r) (a:=s) (out:=⟨.throwValue e,u,[.number lim (.throwValue e)]⟩)
    (coerce_iff.mp first) ?_
  rw [middle,ite_eq_right ok]
  exact .thrown (r:=.number lim) (coerce_iff.mp second)

theorem separator_throws (ok : lim ≠ .undef) (first : toText ops h r = some (.normal s,t))
    (second : toNumber ops t lim = some (.normal x,u))
    (third : toText ops u sep = some (.throwValue e,w)) :
    (plan r sep lim).run ops h =
      some ⟨.throwValue e,w,[.text r (.normal s),.number lim (.normal x),
        .text sep (.throwValue e)]⟩ := by
  apply Executes.run
  refine .next (r:=.text r) (a:=s)
    (out:=⟨.throwValue e,w,[.number lim (.normal x),.text sep (.throwValue e)]⟩)
    (coerce_iff.mp first) ?_
  rw [middle,ite_eq_right ok]
  refine .next (r:=.number lim) (a:=x) (out:=⟨.throwValue e,w,[.text sep (.throwValue e)]⟩)
    (coerce_iff.mp second) ?_
  exact .thrown (r:=.text sep) (coerce_iff.mp third)

end JsProof.Objects.Strings.SplitOrder
